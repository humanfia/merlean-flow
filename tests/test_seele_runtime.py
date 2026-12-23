"""Tests for the 4-tier zero-config Seele runtime and SeeleClient CLI protocol."""

from __future__ import annotations

import json
from contextlib import asynccontextmanager
from typing import Any

from hmz.flows import ExecResult

from _seele.runtime import SeeleClient, open_seele


class _StubShellEnv:
    def __init__(self, handler: Any, *, workdir: str = "/work") -> None:
        self._handler = handler
        self.workdir = workdir
        self.commands: list[list[str]] = []

    async def exec(
        self, argv: Any, *, timeout: float = 0, check: bool = False
    ) -> ExecResult:
        cmd = list(argv)
        self.commands.append(cmd)
        return self._handler(cmd)


class _StubPool:
    def __init__(self) -> None:
        self.nodes: list[_StubShellEnv] = []
        self.released: int = 0

    @asynccontextmanager
    async def acquire(self):
        idx = len(self.nodes)
        node = _StubShellEnv(
            lambda argv, i=idx: ExecResult(
                0,
                f"listening on tcp://10.0.0.{i + 1}:7440\n"
                if "manager" in argv and "start" in argv
                else "ok\n",
                "",
            )
        )
        self.nodes.append(node)
        try:
            yield node
        finally:
            self.released += 1


async def test_seele_client_handles_built_cached_failed_and_infra_retry() -> None:
    responses = [
        # Attempt 1: infra fault -> should auto-retry
        {
            "status": "failed",
            "modules": [
                {
                    "name": "MerLean.A",
                    "state": "infra",
                    "messages": [
                        {
                            "severity": "error",
                            "file": "A.lean",
                            "pos": {"line": 1, "column": 1},
                            "text": "worker disconnected",
                        }
                    ],
                }
            ],
            "files": [{"file": "A.lean", "status": "infra"}],
        },
        # Attempt 2: cached + built -> clean ok
        {
            "status": "ok",
            "modules": [
                {"name": "MerLean.Base", "state": "cached", "messages": []},
                {"name": "MerLean.A", "state": "built", "messages": []},
            ],
            "files": [{"file": "A.lean", "status": "ok"}],
        },
        # Separate failed build
        {
            "status": "failed",
            "modules": [
                {
                    "name": "MerLean.Bad",
                    "state": "failed",
                    "messages": [
                        {
                            "severity": "error",
                            "file": "Bad.lean",
                            "pos": {"line": 4, "column": 9},
                            "text": "type mismatch",
                        }
                    ],
                }
            ],
            "files": [{"file": "Bad.lean", "status": "failed"}],
        },
    ]

    def _handler(argv: list[str]) -> ExecResult:
        if "search" in argv:
            return ExecResult(
                0,
                json.dumps(
                    [
                        {
                            "name": "Nat.add_zero",
                            "module": "Init.Data.Nat.Basic",
                            "source": "mathlib",
                            "signature": "∀ n, n + 0 = n",
                        }
                    ]
                ),
                "",
            )
        payload = responses.pop(0)
        rc = 0 if payload["status"] == "ok" else 1
        return ExecResult(rc, json.dumps(payload), "")

    env = _StubShellEnv(_handler)
    client = SeeleClient(
        env,
        endpoint="unix:///tmp/seele.sock",
        account="proj-1",
        max_infra_retries=3,
        retry_delay_seconds=0.0,
    )

    ok_res = await client.build("A.lean", force=True)
    assert ok_res.status == "ok"
    assert ok_res.attempts == 2
    assert ok_res.is_clean_kernel_proof is True
    assert [m.state for m in ok_res.modules] == ["cached", "built"]
    assert "SEELE_ENDPOINT=unix:///tmp/seele.sock" in env.commands[0]
    assert "SEELE_ACCOUNT=proj-1" in env.commands[0]
    assert "--force" in env.commands[0]

    fail_res = await client.build("Bad.lean")
    assert fail_res.status == "failed"
    assert fail_res.is_clean_kernel_proof is False
    assert fail_res.error_messages[0].line == 4
    assert fail_res.error_messages[0].column == 9

    search_res = await client.search("Nat.add_zero", top_k=5)
    assert len(search_res.hits) == 1
    assert search_res.hits[0].name == "Nat.add_zero"


async def test_open_seele_all_four_tiers(monkeypatch: Any) -> None:
    monkeypatch.delenv("SEELE_ENDPOINT", raising=False)
    monkeypatch.delenv("SEELE_ACCOUNT", raising=False)

    # Tier 1: Existing endpoint
    ws1 = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    async with open_seele(ws1, seele_endpoint="tcp://127.0.0.1:9000") as c1:
        assert c1.tier == "existing"
        assert c1.endpoint == "tcp://127.0.0.1:9000"
    assert ws1.commands == []

    # Tier 2: Multi-node EnvPool (1 manager + 2 workers)
    ws2 = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    pool = _StubPool()
    async with open_seele(ws2, seele_pool=pool, seele_workers=2) as c2:
        assert c2.tier == "pool"
        assert c2.endpoint == "tcp://10.0.0.1:7440"
        assert len(pool.nodes) == 3
    assert pool.released == 3
    assert any("stop" in cmd for cmd in pool.nodes[0].commands)

    # Tier 3: Single SeeleNode
    ws3 = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    node = _StubShellEnv(
        lambda argv: ExecResult(
            0,
            "listening on tcp://10.0.0.9:7440\n"
            if "manager" in argv and "start" in argv
            else "ok\n",
            "",
        )
    )
    async with open_seele(ws3, seele_env=node) as c3:
        assert c3.tier == "node"
        assert c3.endpoint == "tcp://10.0.0.9:7440"
    assert any(cmd[:3] == ["seele", "manager", "start"] for cmd in node.commands)
    assert any(cmd[:3] == ["seele", "worker", "start"] for cmd in node.commands)
    assert any(cmd[:3] == ["seele", "manager", "stop"] for cmd in node.commands)

    # Tier 4: Zero-config local fallback
    ws4 = _StubShellEnv(
        lambda argv: ExecResult(
            0,
            "listening on unix://.seele/seele.sock\n"
            if "manager" in argv and "start" in argv
            else "ok\n",
            "",
        )
    )
    async with open_seele(ws4) as c4:
        assert c4.tier == "local"
        assert c4.endpoint.startswith("unix://")
    assert any(cmd[:3] == ["seele", "manager", "start"] for cmd in ws4.commands)
    assert any(cmd[:3] == ["seele", "worker", "stop"] for cmd in ws4.commands)
