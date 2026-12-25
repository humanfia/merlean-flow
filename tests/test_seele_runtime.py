"""Tests for the 4-tier zero-config Seele runtime, CLI protocol, and Scheme C Stock Lean check."""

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
                f"listening on tcp://worker-{i + 1}:7440\n"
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
        if "seele-stock-check" in argv:
            return ExecResult(204, "", "")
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
        endpoint="unix:///seele.sock",
        account="proj-1",
        max_infra_retries=3,
        retry_delay_seconds=0.0,
    )

    ok_res = await client.build("A.lean", force=True)
    assert ok_res.status == "ok"
    assert ok_res.attempts == 2
    assert ok_res.is_clean_kernel_proof is True
    assert [m.state for m in ok_res.modules] == ["cached", "built"]
    assert "SEELE_ENDPOINT=unix:///seele.sock" in env.commands[0]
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
    async with open_seele(ws1, seele_endpoint="tcp://localhost:9000") as c1:
        assert c1.tier == "existing"
        assert c1.endpoint == "tcp://localhost:9000"
        assert c1.effective_stock_compat == "scheme_c_v3"
    async with open_seele(
        ws1, seele_endpoint="tcp://localhost:9000", stock_compat="off"
    ) as c1_off:
        assert c1_off.effective_stock_compat == "off"
    assert ws1.commands == []

    # Tier 2: Multi-node EnvPool (1 manager + 2 workers)
    ws2 = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    pool = _StubPool()
    async with open_seele(ws2, seele_pool=pool, seele_workers=2) as c2:
        assert c2.tier == "pool"
        assert c2.endpoint == "tcp://worker-1:7440"
        assert len(pool.nodes) == 3
    assert pool.released == 3
    assert any("stop" in cmd for cmd in pool.nodes[0].commands)

    # Tier 3: Single SeeleNode
    ws3 = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    node = _StubShellEnv(
        lambda argv: ExecResult(
            0,
            "listening on tcp://worker-9:7440\n"
            if "manager" in argv and "start" in argv
            else "ok\n",
            "",
        )
    )
    async with open_seele(ws3, seele_env=node) as c3:
        assert c3.tier == "node"
        assert c3.endpoint == "tcp://worker-9:7440"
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
    client = SeeleClient(env, endpoint="tcp://localhost:29500")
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
    ep_file.write_text("tcp://localhost:38123\n", encoding="utf-8")
    ws = _StubShellEnv(lambda argv: ExecResult(0, "", ""))
    async with open_seele(ws, seele_endpoint=f"@{ep_file}") as c_file:
        assert c_file.tier == "existing"
        assert c_file.endpoint == "tcp://localhost:38123"
        assert c_file.effective_stock_compat == "scheme_c_v3"

    events: list[str] = []

    class _FakeServiceSession:
        def __init__(self, name: str) -> None:
            self.name = name
            self.endpoint = "tcp://localhost:41999"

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
        assert c_svc.endpoint == "tcp://localhost:41999"
        assert c_svc.effective_stock_compat == "scheme_c_v3"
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
        if "seele-stock-check" in argv:
            return ExecResult(204, "", "")
        payload = split_responses.pop(0)
        return ExecResult(1, json.dumps(payload), "")

    env = _LakeStubEnv(_handler)
    client = SeeleClient(env, endpoint="tcp://localhost:41999")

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
        lambda argv: (
            ExecResult(204, "", "")
            if "seele-stock-check" in argv
            else ExecResult(1, json.dumps(helper_ok_while_submission_has_sorry), "")
        )
    )
    client = SeeleClient(env, endpoint="tcp://localhost:41999")
    helper_res = await client.build("Submission/Helpers.lean")
    assert helper_res.status == "ok"
    assert helper_res.is_clean_kernel_proof is True


async def test_seele_search_exclude_same_problem_and_sources_preserves_mathlib() -> (
    None
):
    raw_hits = [
        {
            "query": "derived_direct_summand regular ring",
            "verdict": "candidates",
            "hits": [
                {
                    "name": "Submission.derived_direct_summand",
                    "module": "DirectSummand.Submission",
                    "statement": "theorem derived_direct_summand : True",
                    "source": "library",
                    "dataset": "open_problems",
                    "score": 0.99,
                },
                {
                    "name": "direct_summand_conjecture",
                    "module": "Bench.Direct_Summand",
                    "statement": "theorem direct_summand_conjecture : True",
                    "source": "external-bench",
                    "dataset": "external-bench",
                    "score": 0.97,
                },
                {
                    "name": "IsRegularRing.direct_summand_helper",
                    "module": "Mathlib.RingTheory.Regular.IsRegularRing",
                    "statement": "lemma IsRegularRing.direct_summand_helper : True",
                    "source": "mathlib",
                    "dataset": "mathlib",
                    "score": 0.91,
                },
                {
                    "name": "Submission.local_aux",
                    "module": "Submission.Local",
                    "statement": "lemma local_aux : True",
                    "source": "build",
                    "dataset": "build",
                    "metadata": {"account": "my-ds-run"},
                    "score": 0.88,
                },
            ],
        }
    ]
    env = _StubShellEnv(lambda _argv: ExecResult(0, json.dumps(raw_hits), ""))
    client = SeeleClient(
        env,
        endpoint="tcp://localhost:29500",
        account="my-ds-run",
        exclude_sources=("external-bench",),
        exclude_same_problem="direct_summand",
    )
    res = await client.search("derived_direct_summand regular ring", top_k=2)
    assert res.error is None
    assert "-k" in env.commands[0]
    k_idx = env.commands[0].index("-k")
    assert int(env.commands[0][k_idx + 1]) == 22
    assert [h.name for h in res.hits] == [
        "IsRegularRing.direct_summand_helper",
        "Submission.local_aux",
    ]
    assert "direct_summand" in client.anti_copy_prompt_notice()


async def test_unimported_lake_helper_module_builds_via_isolated_stage() -> None:
    files: dict[str, bytes] = {
        "lakefile.toml": (
            b'name = "direct_summand"\n'
            b'defaultTargets = ["Challenge", "Solution", "Submission"]\n\n'
            b'[[lean_lib]]\nname = "ChallengeDeps"\n\n'
            b'[[lean_lib]]\nname = "Submission"\n\n'
            b'[[lean_lib]]\nname = "Challenge"\n\n'
            b'[[lean_lib]]\nname = "Solution"\n'
        ),
        "lean-toolchain": b"leanprover/lean4:v4.28.0\n",
        "lake-manifest.json": b'{"version": "1.1.0", "packages": []}\n',
        "ChallengeDeps.lean": b"import Mathlib\ndef cleanDep : Nat := 1\n",
        "Challenge.lean": b"import ChallengeDeps\ntheorem ch : True := by sorry\n",
        "Solution.lean": b"import Submission\n",
        "Submission.lean": (
            b"import ChallengeDeps\nimport Submission.Helpers\n"
            b"theorem direct_summand : True := by sorry\n"
        ),
        "Submission/Helpers.lean": b"import ChallengeDeps\nlemma helper_ok : True := trivial\n",
        "Submission/ProperCohomology.lean": (
            b"import ChallengeDeps\nimport Submission.Helpers\n"
            b"lemma proper_cohomology_ok : True := helper_ok\n"
        ),
    }
    staged_snapshots: list[dict[str, str]] = []

    class _StagingLakeEnv(_StubShellEnv):
        async def read(self, path: str) -> bytes:
            if path in files:
                return files[path]
            raise EnvFileNotFound(path)

        async def write(self, path: str, data: bytes) -> None:
            files[path] = data

    def _handler(argv: list[str]) -> ExecResult:
        if "seele-stock-check" in argv:
            return ExecResult(204, "", "")
        if "rm" in argv and "-rf" in argv:
            stage_dir = argv[-1].rstrip("/")
            for k in [
                k for k in files if k == stage_dir or k.startswith(stage_dir + "/")
            ]:
                files.pop(k, None)
            return ExecResult(0, "", "")
        target = argv[-1]
        assert target.startswith(".merlean/stage_"), (
            f"expected isolated stage target for un-imported helper, got {target!r}"
        )
        staged_snapshots.append(
            {
                k.removeprefix(target + "/"): v.decode("utf-8")
                for k, v in files.items()
                if k.startswith(target + "/")
            }
        )
        payload = {
            "status": "ok",
            "modules": [
                {"name": "ChallengeDeps", "state": "cached", "messages": []},
                {"name": "Submission.Helpers", "state": "cached", "messages": []},
                {
                    "name": "Submission.ProperCohomology",
                    "state": "built",
                    "messages": [],
                },
            ],
            "files": [
                {
                    "file": f"{target}/Submission/ProperCohomology.lean",
                    "status": "ok",
                    "clean": True,
                }
            ],
        }
        return ExecResult(0, json.dumps(payload), "")

    env = _StagingLakeEnv(_handler)
    client = SeeleClient(env, endpoint="tcp://localhost:41999")
    res = await client.build("Submission/ProperCohomology.lean")
    assert res.status == "ok"
    assert res.is_clean_kernel_proof is True
    assert len(staged_snapshots) == 1
    snap = staged_snapshots[0]
    assert "Submission/ProperCohomology.lean" in snap
    assert "Submission/Helpers.lean" in snap
    assert "ChallengeDeps.lean" in snap
    assert "Challenge.lean" not in snap
    assert "Submission.lean" not in snap
    assert 'roots = ["Submission.ProperCohomology"]' in snap["lakefile.toml"]
    assert not any(k.startswith(".merlean/stage_") for k in files)


async def test_stock_compat_scheme_c_v3_surfaces_max_heartbeats_and_adapted_pass() -> (
    None
):
    primary_ok = {
        "status": "ok",
        "clean": True,
        "modules": [
            {"name": "Submission.DerivedPullback", "state": "built", "messages": []}
        ],
        "files": [
            {"file": "Submission/DerivedPullback.lean", "status": "ok", "clean": True}
        ],
    }
    stock_responses = [
        # 1. Stock Lean 200000 whnf maxHeartbeats failure -> verdict (not infra!)
        (
            1,
            {
                "status": "failed",
                "clean": False,
                "error_kind": "verdict",
                "modules": [
                    {
                        "name": "Submission.DerivedPullback",
                        "state": "built",
                        "messages": [],
                    }
                ],
                "files": [
                    {
                        "file": "Submission/DerivedPullback.lean",
                        "status": "ok",
                        "clean": True,
                    }
                ],
                "scheme_c_results": {
                    "Submission.DerivedPullback": {
                        "module": "Submission.DerivedPullback",
                        "file": "Submission/DerivedPullback.lean",
                        "status": "failed",
                        "source_modified": False,
                        "stock_verified": False,
                        "diagnostics": [
                            "Submission/DerivedPullback.lean:320:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"
                        ],
                        "applied_rules": [],
                        "nanoda_only_divergences": [],
                    }
                },
            },
        ),
        # 2. Stock Lean adapted_pass (synthInstance.maxHeartbeats 20000 exceeded on un-adapted file) -> verdict!
        (
            0,
            {
                "status": "ok",
                "clean": True,
                "modules": [
                    {
                        "name": "Submission.DerivedPullback",
                        "state": "built",
                        "messages": [],
                    }
                ],
                "files": [
                    {
                        "file": "Submission/DerivedPullback.lean",
                        "status": "ok",
                        "clean": True,
                    }
                ],
                "scheme_c_results": {
                    "Submission.DerivedPullback": {
                        "module": "Submission.DerivedPullback",
                        "file": "Submission/DerivedPullback.lean",
                        "status": "adapted_pass",
                        "source_modified": True,
                        "stock_verified": True,
                        "diagnostics": [
                            "Submission/DerivedPullback.lean:568:8: error: (deterministic) timeout at `typeclass`, maximum number of heartbeats (20000) has been reached"
                        ],
                        "applied_rules": ["bump_synthInstance_maxHeartbeats"],
                        "nanoda_only_divergences": [],
                    }
                },
            },
        ),
        # 3. Clean native_pass -> passes!
        (
            0,
            {
                "status": "ok",
                "clean": True,
                "modules": [
                    {
                        "name": "Submission.DerivedPullback",
                        "state": "built",
                        "messages": [],
                    }
                ],
                "files": [
                    {
                        "file": "Submission/DerivedPullback.lean",
                        "status": "ok",
                        "clean": True,
                    }
                ],
                "scheme_c_results": {
                    "Submission.DerivedPullback": {
                        "module": "Submission.DerivedPullback",
                        "file": "Submission/DerivedPullback.lean",
                        "status": "native_pass",
                        "source_modified": False,
                        "stock_verified": True,
                        "diagnostics": [],
                        "applied_rules": [],
                        "nanoda_only_divergences": [],
                    }
                },
            },
        ),
    ]

    def _handler(argv: list[str]) -> ExecResult:
        if "seele-stock-check" in argv:
            rc, payload = stock_responses.pop(0)
            return ExecResult(rc, json.dumps(payload), "")
        return ExecResult(0, json.dumps(primary_ok), "")

    env = _StubShellEnv(_handler)
    client = SeeleClient(
        env,
        endpoint="tcp://localhost:41999",
        stock_compat="scheme_c_v3",
        max_infra_retries=2,
        retry_delay_seconds=0.0,
    )

    r1 = await client.build("Submission/DerivedPullback.lean")
    assert r1.status == "failed"
    assert r1.has_infra_fault is False
    assert r1.error_kind == "verdict"
    assert r1.error_messages[0].line == 320
    assert "maximum number of heartbeats (200000)" in r1.error_messages[0].text

    r2 = await client.build("Submission/DerivedPullback.lean")
    assert r2.status == "failed"
    assert r2.has_infra_fault is False
    assert r2.error_kind == "verdict"
    assert any("20000" in m.text for m in r2.error_messages)
    assert any("source adaptation" in m.text for m in r2.error_messages)

    r3 = await client.build("Submission/DerivedPullback.lean")
    assert r3.status == "ok"
    assert r3.is_clean_kernel_proof is True


async def test_stock_compat_lake_project_stages_without_challenge_lean() -> None:
    files: dict[str, bytes] = {
        "lakefile.toml": (
            b'name = "direct_summand"\n'
            b'defaultTargets = ["Challenge", "Solution", "Submission"]\n\n'
            b'[[lean_lib]]\nname = "ChallengeDeps"\n\n'
            b'[[lean_lib]]\nname = "Submission"\n\n'
            b'[[lean_lib]]\nname = "Challenge"\n\n'
            b'[[lean_lib]]\nname = "Solution"\n'
        ),
        "lean-toolchain": b"leanprover/lean4:v4.28.0\n",
        "lake-manifest.json": b'{"version": "1.1.0", "packages": []}\n',
        "ChallengeDeps.lean": b"import Mathlib\ndef cleanDep : Nat := 1\n",
        "Challenge.lean": b"import ChallengeDeps\ntheorem ch : True := by sorry\n",
        "Solution.lean": b"import Submission\n",
        "Submission.lean": (
            b"import ChallengeDeps\nimport Submission.Helpers\n"
            b"theorem direct_summand : True := helper_ok\n"
        ),
        "Submission/Helpers.lean": b"import ChallengeDeps\nlemma helper_ok : True := trivial\n",
    }
    stock_stage_snapshots: list[dict[str, str]] = []

    class _LakeEnv(_StubShellEnv):
        async def read(self, path: str) -> bytes:
            if path in files:
                return files[path]
            raise EnvFileNotFound(path)

        async def write(self, path: str, data: bytes) -> None:
            files[path] = data

    def _handler(argv: list[str]) -> ExecResult:
        if "rm" in argv and "-rf" in argv:
            stage_dir = argv[-1].rstrip("/")
            for k in [
                k for k in files if k == stage_dir or k.startswith(stage_dir + "/")
            ]:
                files.pop(k, None)
            return ExecResult(0, "", "")
        if "seele-stock-check" in argv:
            stage_dir = argv[-2]
            assert stage_dir.startswith(".merlean/stage_")
            stock_stage_snapshots.append(
                {
                    k.removeprefix(stage_dir + "/"): v.decode("utf-8")
                    for k, v in files.items()
                    if k.startswith(stage_dir + "/")
                }
            )
            payload = {
                "status": "ok",
                "clean": True,
                "modules": [
                    {"name": "ChallengeDeps", "state": "cached", "messages": []},
                    {"name": "Submission.Helpers", "state": "built", "messages": []},
                    {"name": "Submission", "state": "built", "messages": []},
                    {"name": "Solution", "state": "built", "messages": []},
                ],
                "files": [
                    {
                        "file": f"{stage_dir}/Submission/Helpers.lean",
                        "status": "ok",
                        "clean": True,
                    },
                    {
                        "file": f"{stage_dir}/Submission.lean",
                        "status": "ok",
                        "clean": True,
                    },
                    {
                        "file": f"{stage_dir}/Solution.lean",
                        "status": "ok",
                        "clean": True,
                    },
                ],
                "scheme_c_results": {
                    "Submission.Helpers": {
                        "module": "Submission.Helpers",
                        "file": f"{stage_dir}/Submission/Helpers.lean",
                        "status": "native_pass",
                        "source_modified": False,
                        "stock_verified": True,
                        "diagnostics": [],
                        "applied_rules": [],
                        "nanoda_only_divergences": [],
                    },
                    "Submission": {
                        "module": "Submission",
                        "file": f"{stage_dir}/Submission.lean",
                        "status": "native_pass",
                        "source_modified": False,
                        "stock_verified": True,
                        "diagnostics": [],
                        "applied_rules": [],
                        "nanoda_only_divergences": [],
                    },
                    "Solution": {
                        "module": "Solution",
                        "file": f"{stage_dir}/Solution.lean",
                        "status": "native_pass",
                        "source_modified": False,
                        "stock_verified": True,
                        "diagnostics": [],
                        "applied_rules": [],
                        "nanoda_only_divergences": [],
                    },
                },
            }
            return ExecResult(0, json.dumps(payload), "")

        # Primary `seele build --json .` includes failing Challenge.lean
        root_payload = {
            "status": "failed",
            "modules": [
                {"name": "Challenge", "state": "failed", "messages": []},
                {"name": "ChallengeDeps", "state": "cached", "messages": []},
                {"name": "Submission.Helpers", "state": "built", "messages": []},
                {"name": "Submission", "state": "built", "messages": []},
                {"name": "Solution", "state": "built", "messages": []},
            ],
            "files": [
                {"file": "Challenge.lean", "status": "failed", "clean": False},
                {"file": "Submission/Helpers.lean", "status": "ok", "clean": True},
                {"file": "Submission.lean", "status": "ok", "clean": True},
                {"file": "Solution.lean", "status": "ok", "clean": True},
            ],
        }
        return ExecResult(1, json.dumps(root_payload), "")

    env = _LakeEnv(_handler)
    client = SeeleClient(
        env,
        endpoint="tcp://localhost:41999",
        service_backed=True,  # auto -> scheme_c_v3
    )
    res = await client.build(
        "Submission.lean", required_paths=("Submission/Helpers.lean",)
    )
    assert res.status == "ok"
    assert res.is_clean_kernel_proof is True
    assert len(stock_stage_snapshots) == 1
    snap = stock_stage_snapshots[0]
    assert "Challenge.lean" not in snap
    assert "Submission.lean" in snap
    assert "Submission/Helpers.lean" in snap
    assert "Solution.lean" in snap
    assert not any(k.startswith(".merlean/stage_") for k in files)
