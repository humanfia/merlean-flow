"""Tests for the 4-tier zero-config Seele runtime and SeeleClient CLI protocol."""

from __future__ import annotations

import json
import sys
import types
from contextlib import asynccontextmanager
from pathlib import Path
from typing import Any

from hmz.flows import EnvFileNotFound, ExecResult

from _seele.runtime import (
    SeeleBuildResult,
    SeeleClient,
    SeeleMessage,
    SeeleModuleResult,
    open_seele,
)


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


async def test_seele_search_parses_real_query_result_openrpc_payload() -> None:
    query_results_payload = [
        {
            "query": "IsRegularRing direct summand",
            "verdict": "candidates",
            "unknown_words": [],
            "hits": [
                {
                    "doc": 42,
                    "score": 0.95,
                    "exact": False,
                    "literal": False,
                    "missing": [],
                    "name": "IsRegularRing.of_polynomial",
                    "module": "Mathlib.RingTheory.Regular.IsRegularRing",
                    "statement": "theorem IsRegularRing.of_polynomial (A : Type*) : True",
                    "metadata": None,
                    "source": None,
                    "dataset": "mathlib",
                    "row": 7,
                },
                {
                    "doc": 99,
                    "score": 0.81,
                    "exact": False,
                    "literal": False,
                    "missing": [],
                    "name": None,
                    "module": None,
                    "statement": "instance : Additive F",
                    "metadata": {"labels": ["sheaf"]},
                    "source": "library",
                    "dataset": "library",
                    "row": 1,
                },
            ],
        }
    ]
    env = _StubShellEnv(
        lambda argv: ExecResult(0, json.dumps(query_results_payload), "")
    )
    client = SeeleClient(env, endpoint="tcp://127.0.0.1:29500")
    res = await client.search("IsRegularRing direct summand", top_k=5)
    assert res.error is None
    assert len(res.hits) == 2
    assert res.hits[0].name == "IsRegularRing.of_polynomial"
    assert (
        res.hits[0].signature
        == "theorem IsRegularRing.of_polynomial (A : Type*) : True"
    )
    assert res.hits[0].source == "mathlib"
    assert res.hits[0].doc == ""
    assert res.hits[1].name == "(unnamed)"
    assert res.hits[1].source == "library"


def test_seele_axiom_regex_catches_protocol_not_allowed_message() -> None:
    res = SeeleBuildResult(
        status="failed",
        modules=[
            SeeleModuleResult(
                name="Submission",
                state="failed",
                messages=[
                    SeeleMessage(
                        severity="error",
                        file="Submission.lean",
                        line=10,
                        column=1,
                        text="'direct_summand' depends on axioms that are not allowed: badAx1, badAx2",
                    )
                ],
            )
        ],
    )
    assert res.non_standard_axioms == ["badAx1", "badAx2"]
    assert res.is_clean_kernel_proof is False


async def test_open_seele_resolves_service_spec_and_endpoint_file(
    tmp_path: Path, monkeypatch: Any
) -> None:
    ep_file = tmp_path / "bridge.endpoint"
    ep_file.write_text("tcp://127.0.0.1:38123\n", encoding="utf-8")
    ws = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    async with open_seele(ws, seele_endpoint=f"@{ep_file}") as c_file:
        assert c_file.tier == "existing"
        assert c_file.endpoint == "tcp://127.0.0.1:38123"

    events: list[str] = []

    class _FakeServiceSession:
        def __init__(self, name: str) -> None:
            self.name = name
            self.endpoint = "tcp://127.0.0.1:41999"

        async def __aenter__(self) -> _FakeServiceSession:
            events.append(f"enter:{self.name}")
            return self

        async def __aexit__(self, *exc: object) -> None:
            events.append(f"exit:{self.name}")

    fake_pkg = types.ModuleType("hmzprover")
    fake_svc_pkg = types.ModuleType("hmzprover.seele_service")
    fake_client_mod = types.ModuleType("hmzprover.seele_service.client")
    fake_client_mod.SeeleServiceSession = _FakeServiceSession  # type: ignore[attr-defined]
    monkeypatch.setitem(sys.modules, "hmzprover", fake_pkg)
    monkeypatch.setitem(sys.modules, "hmzprover.seele_service", fake_svc_pkg)
    monkeypatch.setitem(sys.modules, "hmzprover.seele_service.client", fake_client_mod)

    async with open_seele(ws, seele_endpoint="@service:ds-flows") as c_svc:
        assert c_svc.tier == "existing"
        assert c_svc.endpoint == "tcp://127.0.0.1:41999"
        assert events == ["enter:ds-flows"]
    assert events == ["enter:ds-flows", "exit:ds-flows"]


async def test_lake_project_build_scopes_submission_and_ignores_challenge_sorry() -> (
    None
):
    class _LakeStubEnv(_StubShellEnv):
        async def read(self, path: str) -> bytes:
            if path == "lakefile.toml":
                return b'name = "direct_summand"\n'
            raise EnvFileNotFound(path)

    split_responses = [
        # Call 1: Submission.lean still fails, Challenge.lean also has template sorry
        {
            "status": "failed",
            "modules": [
                {
                    "name": "Challenge",
                    "state": "failed",
                    "messages": [
                        {
                            "severity": "error",
                            "file": "Challenge.lean",
                            "pos": {"line": 47, "column": 2},
                            "text": "declaration uses 'sorry'",
                        }
                    ],
                },
                {
                    "name": "Submission",
                    "state": "failed",
                    "messages": [
                        {
                            "severity": "error",
                            "file": "Submission.lean",
                            "pos": {"line": 53, "column": 2},
                            "text": "unsolved goals",
                        }
                    ],
                },
            ],
            "files": [
                {"file": "Challenge.lean", "status": "failed", "clean": False},
                {"file": "Submission.lean", "status": "failed", "clean": False},
                {"file": "Solution.lean", "status": "failed", "clean": False},
            ],
        },
        # Call 2: Submission.lean + Solution.lean both ok/clean while Challenge.lean keeps sorry
        {
            "status": "failed",
            "modules": [
                {
                    "name": "Challenge",
                    "state": "failed",
                    "messages": [
                        {
                            "severity": "error",
                            "file": "Challenge.lean",
                            "pos": {"line": 47, "column": 2},
                            "text": "declaration uses 'sorry'",
                        }
                    ],
                },
                {"name": "ChallengeDeps", "state": "cached", "messages": []},
                {"name": "Submission", "state": "built", "messages": []},
                {"name": "Solution", "state": "built", "messages": []},
            ],
            "files": [
                {"file": "Challenge.lean", "status": "failed", "clean": False},
                {"file": "Submission.lean", "status": "ok", "clean": True},
                {"file": "Solution.lean", "status": "ok", "clean": True},
            ],
        },
    ]

    def _handler(argv: list[str]) -> ExecResult:
        payload = split_responses.pop(0)
        return ExecResult(1, json.dumps(payload), "")

    env = _LakeStubEnv(_handler)
    client = SeeleClient(env, endpoint="tcp://127.0.0.1:41999")

    fail_res = await client.build("Submission.lean")
    assert env.commands[0][-1] == "."
    assert fail_res.status == "failed"
    assert [m.file for m in fail_res.all_messages] == ["Submission.lean"]

    ok_res = await client.build("Submission.lean")
    assert ok_res.status == "ok"
    assert ok_res.is_clean_kernel_proof is True
    assert [m.name for m in ok_res.modules] == [
        "ChallengeDeps",
        "Submission",
        "Solution",
    ]


async def test_lake_project_build_scopes_helper_module_while_submission_still_has_sorry() -> (
    None
):
    class _LakeStubEnv(_StubShellEnv):
        async def read(self, path: str) -> bytes:
            if path == "lakefile.toml":
                return b'name = "direct_summand"\n'
            raise EnvFileNotFound(path)

    helper_ok_while_submission_has_sorry = {
        "status": "failed",
        "modules": [
            {"name": "Submission.Helpers", "state": "built", "messages": []},
            {
                "name": "Submission",
                "state": "built",
                "messages": [
                    {
                        "severity": "warning",
                        "file": "Submission.lean",
                        "pos": {"line": 54, "column": 2},
                        "text": "declaration uses 'sorry'",
                    }
                ],
            },
        ],
        "files": [
            {"file": "Submission/Helpers.lean", "status": "ok", "clean": True},
            {"file": "Submission.lean", "status": "ok", "clean": False},
            {"file": "Solution.lean", "status": "ok", "clean": False},
        ],
    }
    env = _LakeStubEnv(
        lambda _argv: ExecResult(
            1, json.dumps(helper_ok_while_submission_has_sorry), ""
        )
    )
    client = SeeleClient(env, endpoint="tcp://127.0.0.1:41999")
    helper_res = await client.build("Submission/Helpers.lean")
    assert helper_res.status == "ok"
    assert helper_res.is_clean_kernel_proof is True
