"""Comprehensive Scheme C v3 Stock Lean + nanoda hardening tests across MerLean workflows.

Covers all 4 audit invariants:
1. Interactive ``lean_build`` CLI in ``heavy`` / ``prove`` / ``formalize`` / ``lite`` runs
   ``scheme_c_v3`` Stock Lean (+ ``nanoda`` on root/certificate) during Prover turns.
2. ``adapted_pass`` transactional writeback + second-pass ``native_pass`` verification,
   and strict rejection/rollback on unsound tokens, ``type_sha`` drift, protected files,
   hash mismatches, or failed second-pass verification.
3. ``stock_compat="auto"`` activates ``scheme_c_v3`` across all live Seele endpoints
   (``@service:<name>``, ``http://``, ``https://``, ``ws://``, ``wss://``, ``tcp://``,
   ``unix://``, ``@<file>``, and Tiers 1-4), normalizing HTTP/WS/TLS endpoints for CLI use
   while gracefully skipping unimplemented offline unit-test stubs.
4. Root completion in ``heavy`` and ``lite`` verifies ``Solution.lean`` + ``Submission.lean``
   + all transitive ``Submission/*.lean`` modules (excluding ``Challenge.lean``'s template
   ``sorry``) with ``scheme_c_v3`` Stock Lean + ``nanoda`` before marking ``PROVED``.
"""

from __future__ import annotations

import asyncio
import base64
import hashlib
import json
import os
import subprocess
import sys
import types
from contextlib import nullcontext
from pathlib import Path
from typing import Any

import pytest
from hmz.flows import ExecResult
from hmz.sdk.faking import FakeAgentDriver, FakeEnvDriver, run_fake

import __init__ as merlean
from _core.plan_store import PlanStore
from _core.research_grade import GradeEngine, GradeRecord
from _seele.runtime import (
    _STOCK_COMPAT_PY_SCRIPT,
    SeeleClient,
    _LocalTlsBridge,
    open_seele,
)
from _workflows import heavy
from _workflows.schemas import (
    AuditVerdict,
    CompileFixReport,
    FormalizationSpec,
    PlanNodeSpec,
    RoutePitch,
)
from _workflows.submission import ROOT, ds_type_sha, verify_ds_types
from tests.kit import loaded, make_seele_handler


def _sha256(data: bytes | str) -> str:
    raw = data.encode("utf-8") if isinstance(data, str) else data
    return hashlib.sha256(raw).hexdigest()


def _b64(data: bytes | str) -> str:
    raw = data.encode("utf-8") if isinstance(data, str) else data
    return base64.b64encode(raw).decode("ascii")


def _extract_env_map(argv: list[str]) -> dict[str, str]:
    out: dict[str, str] = {}
    if argv and argv[0] == "env":
        idx = 1
        while idx < len(argv) and "=" in argv[idx]:
            k, v = argv[idx].split("=", 1)
            out[k] = v
            idx += 1
    return out


def _nanoda_pass_row(
    mod_name: str,
    file_path: str,
    source_bytes: bytes | None = None,
) -> dict[str, Any]:
    digest = _sha256(source_bytes) if source_bytes is not None else "a" * 64
    return {
        "module": mod_name,
        "file": file_path,
        "status": "native_pass",
        "source_modified": False,
        "stock_verified": True,
        "nanoda_verified": True,
        "pre_sha256": digest,
        "post_sha256": digest,
        "nanoda_check": {
            "verdict": "pass",
            "returncode": 0,
            "source_sha256": digest,
        },
        "diagnostics": [],
        "applied_rules": [],
        "nanoda_only_divergences": [],
    }


# ---------------------------------------------------------------------------
# Check #1: Interactive `lean_build` CLI in `heavy` and `lite`
# ---------------------------------------------------------------------------


async def test_check1_heavy_interactive_lean_build_catches_scheme_c_and_repairs_in_turn() -> (
    None
):
    """Prover's interactive `lean_build check` runs `scheme_c_v3` (+ `nanoda` on root) in-turn."""
    flow = loaded("heavy")

    lakefile_toml = (
        'name = "merlean_sc_check1"\n'
        'defaultTargets = ["Challenge", "Solution", "Submission"]\n\n'
        '[[lean_lib]]\nname = "ChallengeDeps"\n\n'
        '[[lean_lib]]\nname = "Challenge"\n\n'
        '[[lean_lib]]\nname = "Submission"\nglobs = ["Submission.*"]\n\n'
        '[[lean_lib]]\nname = "Solution"\n'
    )
    initial_files: dict[str, bytes] = {
        "lakefile.toml": lakefile_toml.encode("utf-8"),
        "lean-toolchain": b"leanprover/lean4:v4.28.0\n",
        "ChallengeDeps.lean": b"def baseConst : Nat := 0\n",
        "Challenge.lean": b"import ChallengeDeps\ntheorem main_goal (n : Nat) : n + 0 = n := by sorry\n",
        "Submission/Helper.lean": b"import ChallengeDeps\nlemma helper_goal (n : Nat) : n + 0 = n := by sorry\n",
        "Submission.lean": b"import ChallengeDeps\ntheorem main_goal (n : Nat) : n + 0 = n := by sorry\n",
        "Solution.lean": (
            b"import ChallengeDeps\nimport Submission\n"
            b"theorem check_main : \xe2\x88\x80 n : Nat, n + 0 = n := main_goal\n"
        ),
    }

    cli_events: list[tuple[str, int, dict[str, Any]]] = []
    stock_calls: list[tuple[str, dict[str, str]]] = []

    async def _run_handler(cmd: Any, env: Any) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        env_map = _extract_env_map(argv)
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]

        if sub[:2] == ["rm", "-rf"]:
            stage_dir = sub[-1].rstrip("/")
            if stage_dir in env.files or any(
                k.startswith(stage_dir + "/") for k in env.files
            ):
                await env.remove(stage_dir)
            return ExecResult(0, "", "")

        if sub[:2] == ["seele", "search"]:
            hits = [
                {
                    "name": "Submission.main_goal",
                    "module": "BenchSame.Submission",
                    "source": "bench_same_prob",
                    "signature": "same problem leak",
                    "score": 0.99,
                },
                {
                    "name": "Nat.add_zero",
                    "module": "Init.Data.Nat.Basic",
                    "source": "mathlib",
                    "signature": "\xe2\x88\x80 n : Nat, n + 0 = n",
                    "score": 0.95,
                },
            ]
            return ExecResult(0, json.dumps({"results": hits}), "")

        if sub[:2] == ["seele", "build"]:
            target = sub[-1]
            # Primary PaperLean build passes once `sorry` is removed, even before
            # Stock Lean heartbeat limits are satisfied!
            helper_src = env.files.get("Submission/Helper.lean", b"").decode("utf-8")
            sub_src = env.files.get("Submission.lean", b"").decode("utf-8")
            if target.startswith(".merlean/stage_"):
                return ExecResult(
                    0,
                    json.dumps(
                        {
                            "status": "ok",
                            "modules": [
                                {
                                    "name": "ChallengeDeps",
                                    "state": "cached",
                                    "messages": [],
                                },
                                {
                                    "name": "Submission.Helper",
                                    "state": "built",
                                    "messages": [],
                                },
                            ],
                            "files": [
                                {
                                    "file": f"{target}/Submission/Helper.lean",
                                    "status": "ok",
                                    "clean": True,
                                }
                            ],
                        }
                    ),
                    "",
                )
            sub_clean = "sorry" not in sub_src
            helper_clean = "sorry" not in helper_src
            return ExecResult(
                1,
                json.dumps(
                    {
                        "status": "failed",
                        "modules": [
                            {
                                "name": "ChallengeDeps",
                                "state": "cached",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Helper",
                                "state": "built" if helper_clean else "failed",
                                "messages": [],
                            },
                            {
                                "name": "Submission",
                                "state": "built" if sub_clean else "failed",
                                "messages": [],
                            },
                            {
                                "name": "Solution",
                                "state": "built" if sub_clean else "failed",
                                "messages": [],
                            },
                            {
                                "name": "Challenge",
                                "state": "built",
                                "messages": [
                                    {
                                        "severity": "warning",
                                        "file": "Challenge.lean",
                                        "line": 2,
                                        "column": 42,
                                        "text": "declaration uses 'sorry'",
                                    }
                                ],
                            },
                        ],
                        "files": [
                            {
                                "file": "Submission/Helper.lean",
                                "status": "ok",
                                "clean": helper_clean,
                            },
                            {
                                "file": "Submission.lean",
                                "status": "ok",
                                "clean": sub_clean,
                            },
                            {
                                "file": "Solution.lean",
                                "status": "ok",
                                "clean": sub_clean,
                            },
                            {
                                "file": "Challenge.lean",
                                "status": "ok",
                                "clean": False,
                            },
                        ],
                    }
                ),
                "",
            )

        if "seele-stock-check" in sub:
            stage_dir = sub[-2]
            stock_calls.append((stage_dir, env_map))
            staged_helper = env.files.get(
                f"{stage_dir}/Submission/Helper.lean", b""
            ).decode("utf-8")
            is_root_stage = f"{stage_dir}/Solution.lean" in env.files

            # Reject un-scoped heavy proof until Prover adds Stock-safe proof!
            if "expensive_paperlean_only" in staged_helper:
                return ExecResult(
                    1,
                    json.dumps(
                        {
                            "status": "failed",
                            "clean": False,
                            "error_code": "COMPILER_ERROR",
                            "modules": [
                                {
                                    "name": "Submission.Helper",
                                    "state": "failed",
                                    "messages": [],
                                }
                            ],
                            "files": [
                                {
                                    "file": f"{stage_dir}/Submission/Helper.lean",
                                    "status": "failed",
                                    "clean": False,
                                }
                            ],
                            "scheme_c_results": {
                                "Submission.Helper": {
                                    "module": "Submission.Helper",
                                    "file": f"{stage_dir}/Submission/Helper.lean",
                                    "status": "failed",
                                    "source_modified": False,
                                    "stock_verified": False,
                                    "diagnostics": [
                                        "Submission/Helper.lean:3:2: error: (deterministic) timeout at typeclass, maximum number of heartbeats (20000) has been reached"
                                    ],
                                    "applied_rules": [],
                                    "nanoda_only_divergences": [],
                                }
                            },
                        }
                    ),
                    "",
                )

            if not is_root_stage:
                return ExecResult(
                    0,
                    json.dumps(
                        {
                            "status": "ok",
                            "clean": True,
                            "modules": [
                                {
                                    "name": "Submission.Helper",
                                    "state": "built",
                                    "messages": [],
                                }
                            ],
                            "files": [
                                {
                                    "file": f"{stage_dir}/Submission/Helper.lean",
                                    "status": "ok",
                                    "clean": True,
                                }
                            ],
                            "scheme_c_results": {
                                "Submission.Helper": _nanoda_pass_row(
                                    "Submission.Helper",
                                    f"{stage_dir}/Submission/Helper.lean",
                                    staged_helper.encode("utf-8"),
                                )
                            },
                        }
                    ),
                    "",
                )

            staged_sub = env.files[f"{stage_dir}/Submission.lean"]
            staged_sol = env.files[f"{stage_dir}/Solution.lean"]
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {
                                "name": "ChallengeDeps",
                                "state": "cached",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Helper",
                                "state": "built",
                                "messages": [],
                            },
                            {"name": "Submission", "state": "built", "messages": []},
                            {"name": "Solution", "state": "built", "messages": []},
                        ],
                        "files": [
                            {
                                "file": f"{stage_dir}/Submission/Helper.lean",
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
                            "Submission.Helper": _nanoda_pass_row(
                                "Submission.Helper",
                                f"{stage_dir}/Submission/Helper.lean",
                                staged_helper.encode("utf-8"),
                            ),
                            "Submission": _nanoda_pass_row(
                                "Submission",
                                f"{stage_dir}/Submission.lean",
                                staged_sub,
                            ),
                            "Solution": _nanoda_pass_row(
                                "Solution",
                                f"{stage_dir}/Solution.lean",
                                staged_sol,
                            ),
                        },
                    }
                ),
                "",
            )

        return ExecResult(0, "", "")

    spec = FormalizationSpec(
        target_id="root",
        target_file="Submission.lean",
        target_decl="main_goal",
        target_signature="theorem main_goal (n : Nat) : n + 0 = n",
        nodes=[
            PlanNodeSpec(
                id="lem1",
                title="Helper Goal",
                statement="∀ n : Nat, n + 0 = n",
                node_class="NOVEL",
                lean_file="Submission/Helper.lean",
                lean_decl="helper_goal",
                deps=[],
            ),
            PlanNodeSpec(
                id="root",
                title="Main Goal",
                statement="∀ n : Nat, n + 0 = n",
                node_class="TARGET",
                lean_file="Submission.lean",
                lean_decl="main_goal",
                deps=["lem1"],
            ),
        ],
    )

    def _planner(prompt: str, **_kw: Any) -> str:
        if "DECOMPOSE" in prompt or "FORMAL" in prompt:
            return spec.model_dump_json()
        return "Natural-language proof by Nat.add_zero."

    def _explorer(_p: str, **_kw: Any) -> str:
        return RoutePitch(
            angle="algebraic-identity",
            route="nat-add-zero",
            representation="Nat",
            skeleton=["Nat.add_zero"],
            viability="strong",
        ).model_dump_json()

    def _auditor(_p: str, **_kw: Any) -> str:
        return AuditVerdict(
            lens="audit", passed=True, summary="Clean proof."
        ).model_dump_json()

    workspace = FakeEnvDriver(files=initial_files, run=_run_handler)

    async def _prover(prompt: str, *, session: Any, **_kw: Any) -> str:
        assert "SEELE_ENV: SEELE_ENDPOINT=tcp://seele.example.invalid:29500" in prompt
        assert "SEELE_STOCK_COMPAT=scheme_c_v3" in prompt
        assert "BUILD_TOOL: lean_build check --file " in prompt

        if "FILE: Submission/Helper.lean" in prompt:
            # Verify interactive search filters out same-problem leaks while preserving Mathlib.
            s_rc, s_out, _ = await session.run_cli(
                ["lean_build", "search", "--query", "Nat.add_zero", "--top-k", "5"]
            )
            assert s_rc == 0
            s_json = json.loads(s_out)
            assert [h["name"] for h in s_json["hits"]] == ["Nat.add_zero"]

            # First edit passes PaperLean (`0` sorry) but trips Stock Lean 20k synthInstance limit!
            await workspace.write(
                "Submission/Helper.lean",
                b"import ChallengeDeps\n"
                b"-- expensive_paperlean_only\n"
                b"lemma helper_goal (n : Nat) : n + 0 = n := by\n"
                b"  exact Nat.add_zero n\n",
            )
            bad_rc, _, bad_err = await session.run_cli(
                ["lean_build", "check", "--file", "Submission/Helper.lean"]
            )
            assert bad_rc == 1
            bad_json = json.loads(bad_err)
            assert bad_json["stock_compat"] == "scheme_c_v3"
            assert bad_json["is_clean_kernel_proof"] is False
            cli_events.append(("helper_fail", bad_rc, bad_json))

            # Prover repairs Stock Lean failure in the same interactive turn!
            await workspace.write(
                "Submission/Helper.lean",
                b"import ChallengeDeps\n"
                b"lemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            )
            good_rc, good_out, _ = await session.run_cli(
                ["lean_build", "check", "--file", "Submission/Helper.lean"]
            )
            assert good_rc == 0
            good_json = json.loads(good_out)
            assert good_json["is_clean_kernel_proof"] is True
            assert good_json["stock_compat"] == "scheme_c_v3"
            cli_events.append(("helper_ok", good_rc, good_json))
            return CompileFixReport(
                file="Submission/Helper.lean",
                decl="helper_goal",
                result="clean",
                summary="Proved helper_goal within Stock Lean limits.",
                signature="lemma helper_goal (n : Nat) : n + 0 = n",
            ).model_dump_json()

        # Root Submission.lean turn
        await workspace.write(
            "Submission.lean",
            b"import ChallengeDeps\nimport Submission.Helper\n"
            b"theorem main_goal (n : Nat) : n + 0 = n := helper_goal n\n",
        )
        root_rc, root_out, _ = await session.run_cli(
            ["lean_build", "check", "--file", "Submission.lean"]
        )
        assert root_rc == 0
        root_json = json.loads(root_out)
        assert root_json["is_clean_kernel_proof"] is True
        assert root_json["check_nanoda"] is True
        cli_events.append(("root_ok", root_rc, root_json))
        return CompileFixReport(
            file="Submission.lean",
            decl="main_goal",
            result="clean",
            summary="Proved main_goal via helper_goal.",
            signature="theorem main_goal (n : Nat) : n + 0 = n",
        ).model_dump_json()

    res = await run_fake(
        flow,
        "Prove ∀ n : Nat, n + 0 = n.",
        agents={
            "planner": FakeAgentDriver(reply=_planner),
            "explorer": FakeAgentDriver(reply=_explorer),
            "prover": FakeAgentDriver(reply=_prover),
            "auditor": FakeAgentDriver(reply=_auditor),
        },
        local=workspace,
        params={
            "seele_endpoint": "http://seele.example.invalid:29500/rpc",
            "exclude_same_problem": "bench_same_prob",
            "angles": "algebraic-identity",
            "target_files": "Submission.lean",
        },
    )

    assert res["grade"] == "GOLD"
    assert res["cone_proved"] is True
    assert [tag for tag, _, _ in cli_events] == ["helper_fail", "helper_ok", "root_ok"]
    assert any(env_map.get("SEELE_CHECK_NANODA") == "1" for _, env_map in stock_calls)


async def test_check1_lite_interactive_lean_build_enforces_scheme_c_and_nanoda() -> (
    None
):
    """In `lite`, Prover's interactive `lean_build check` enforces `scheme_c_v3` + `nanoda`."""
    flow = loaded("lite")
    cert_path = "MerLean/Certificate.lean"
    cli_rcs: list[int] = []

    def _run_handler(cmd: Any, env: Any) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        env_map = _extract_env_map(argv)
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]

        if sub[:2] == ["seele", "search"]:
            return ExecResult(0, json.dumps({"results": []}), "")

        if sub[:2] == ["seele", "build"]:
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "modules": [
                            {
                                "name": "MerLean.Certificate",
                                "state": "built",
                                "messages": [],
                            }
                        ],
                        "files": [{"file": cert_path, "status": "ok", "clean": True}],
                    }
                ),
                "",
            )

        if "seele-stock-check" in sub:
            assert env_map.get("SEELE_CHECK_NANODA") == "1"
            assert env_map.get("SEELE_ENDPOINT") == "tcp://seele.example.invalid:29505"
            src = env.files.get(cert_path, b"").decode("utf-8")
            if "slow_tactic" in src:
                return ExecResult(
                    1,
                    json.dumps(
                        {
                            "status": "failed",
                            "clean": False,
                            "error_code": "COMPILER_ERROR",
                            "modules": [
                                {
                                    "name": "MerLean.Certificate",
                                    "state": "failed",
                                    "messages": [],
                                }
                            ],
                            "files": [
                                {"file": cert_path, "status": "failed", "clean": False}
                            ],
                            "scheme_c_results": {
                                "MerLean.Certificate": {
                                    "module": "MerLean.Certificate",
                                    "file": cert_path,
                                    "status": "failed",
                                    "source_modified": False,
                                    "stock_verified": False,
                                    "diagnostics": [
                                        f"{cert_path}:2:0: error: maximum number of heartbeats (200000) has been reached"
                                    ],
                                    "applied_rules": [],
                                    "nanoda_only_divergences": [],
                                }
                            },
                        }
                    ),
                    "",
                )
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {
                                "name": "MerLean.Certificate",
                                "state": "built",
                                "messages": [],
                            }
                        ],
                        "files": [{"file": cert_path, "status": "ok", "clean": True}],
                        "scheme_c_results": {
                            "MerLean.Certificate": _nanoda_pass_row(
                                "MerLean.Certificate", cert_path, src.encode("utf-8")
                            )
                        },
                    }
                ),
                "",
            )

        return ExecResult(0, "", "")

    lite_ws = FakeEnvDriver(run=_run_handler)

    async def _prover(prompt: str, *, session: Any, **_kw: Any) -> str:
        assert "BUILD_TOOL: lean_build check --file MerLean/Certificate.lean" in prompt
        await lite_ws.write(
            cert_path,
            b"-- slow_tactic\ntheorem cert_thm : 1 + 1 = 2 := rfl\n",
        )
        r1_rc, _, _ = await session.run_cli(
            ["lean_build", "check", "--file", cert_path]
        )
        cli_rcs.append(r1_rc)
        assert r1_rc == 1

        await lite_ws.write(cert_path, b"theorem cert_thm : 1 + 1 = 2 := rfl\n")
        r2_rc, _, _ = await session.run_cli(
            ["lean_build", "check", "--file", cert_path]
        )
        cli_rcs.append(r2_rc)
        assert r2_rc == 0
        return CompileFixReport(
            file=cert_path,
            decl="cert_thm",
            result="clean",
            summary="Proved and verified with Stock Lean + nanoda.",
            signature="theorem cert_thm : 1 + 1 = 2",
        ).model_dump_json()

    res = await run_fake(
        flow,
        "Prove 1 + 1 = 2.",
        agents={
            "planner": FakeAgentDriver(reply="Trivial by reflexivity."),
            "explorer": FakeAgentDriver(
                reply=RoutePitch(
                    angle="algebraic-identity",
                    route="rfl-route",
                    representation="Nat",
                    skeleton=["rfl"],
                    viability="strong",
                ).model_dump_json()
            ),
            "auditor": FakeAgentDriver(
                reply=AuditVerdict(
                    lens="skeptic", passed=True, summary="Valid."
                ).model_dump_json()
            ),
            "prover": FakeAgentDriver(reply=_prover),
        },
        local=lite_ws,
        params={
            "seele_endpoint": "ws://seele.example.invalid:29505/rpc",
            "angles": "algebraic-identity",
        },
    )
    assert res["grade"] == "SILVER"
    assert res["certificate_passed"] is True
    assert cli_rcs == [1, 0]


def test_check1_prover_cli_wiring_preserves_deny_paths_and_non_tool_harnesses() -> None:
    """`Prover` uses `FakeCli` (`_clis`) rather than `FakeToolAgentMixin` so all harnesses work."""
    from hmz.flows import FakeToolAgentMixin

    assert FakeToolAgentMixin not in merlean.Prover.__mro__
    assert any(cli.name == "lean_build" for cli in merlean.Prover._clis)
    narrowed = merlean.Prover.with_deny_paths(("/restricted/bench",))
    assert any(cli.name == "lean_build" for cli in narrowed._clis)


# ---------------------------------------------------------------------------
# Check #2: `adapted_pass` Writeback vs Strict Rejection & Rollback
# ---------------------------------------------------------------------------


async def test_check2_adapted_pass_valid_writeback_persists_stock_native_source_on_disk() -> (
    None
):
    """Valid `adapted_pass` writes adapted source to disk and confirms 2nd-pass `native_pass`."""
    pre_src = (
        "import ChallengeDeps\n"
        "lemma helper_goal (n : Nat) : n + 0 = n := by\n"
        "  simpa using Nat.add_zero n\n"
    )
    adapted_src = (
        "import ChallengeDeps\n"
        "set_option synthInstance.maxHeartbeats 80000 in\n"
        "lemma helper_goal (n : Nat) : n + 0 = n := by\n"
        "  simpa using Nat.add_zero n\n"
    )
    files: dict[str, bytes] = {
        "lakefile.toml": (
            b'name = "wb_test"\n'
            b'defaultTargets = ["Challenge", "Solution", "Submission"]\n\n'
            b'[[lean_lib]]\nname = "ChallengeDeps"\n\n'
            b'[[lean_lib]]\nname = "Submission"\nglobs = ["Submission.*"]\n\n'
            b'[[lean_lib]]\nname = "Solution"\n'
        ),
        "lean-toolchain": b"leanprover/lean4:v4.28.0\n",
        "ChallengeDeps.lean": b"def c : Nat := 0\n",
        "Submission/Helper.lean": pre_src.encode("utf-8"),
        "Submission.lean": (
            b"import ChallengeDeps\nimport Submission.Helper\n"
            b"theorem root_goal (n : Nat) : n + 0 = n := helper_goal n\n"
        ),
        "Solution.lean": b"import Submission\n",
    }

    stock_passes = 0

    async def _run(cmd: Any, env: Any) -> ExecResult:
        nonlocal stock_passes
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]

        if sub[:2] == ["rm", "-rf"]:
            stage_dir = sub[-1].rstrip("/")
            if stage_dir in env.files or any(
                k.startswith(stage_dir + "/") for k in env.files
            ):
                await env.remove(stage_dir)
            return ExecResult(0, "", "")

        if sub[:2] == ["seele", "build"]:
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "modules": [
                            {
                                "name": "ChallengeDeps",
                                "state": "cached",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Helper",
                                "state": "built",
                                "messages": [],
                            },
                            {"name": "Submission", "state": "built", "messages": []},
                            {"name": "Solution", "state": "built", "messages": []},
                        ],
                        "files": [
                            {
                                "file": "Submission/Helper.lean",
                                "status": "ok",
                                "clean": True,
                            },
                            {
                                "file": "Submission.lean",
                                "status": "ok",
                                "clean": True,
                            },
                            {"file": "Solution.lean", "status": "ok", "clean": True},
                        ],
                    }
                ),
                "",
            )

        if "seele-stock-check" in sub:
            stock_passes += 1
            stage_dir = sub[-2]
            staged_bytes = env.files[f"{stage_dir}/Submission/Helper.lean"]
            if stock_passes == 1:
                assert staged_bytes == pre_src.encode("utf-8")
                return ExecResult(
                    0,
                    json.dumps(
                        {
                            "status": "ok",
                            "clean": True,
                            "modules": [
                                {
                                    "name": "Submission.Helper",
                                    "state": "built",
                                    "messages": [],
                                }
                            ],
                            "files": [
                                {
                                    "file": f"{stage_dir}/Submission/Helper.lean",
                                    "status": "ok",
                                    "clean": True,
                                }
                            ],
                            "scheme_c_results": {
                                "Submission.Helper": {
                                    "module": "Submission.Helper",
                                    "file": f"{stage_dir}/Submission/Helper.lean",
                                    "status": "adapted_pass",
                                    "source_modified": True,
                                    "stock_verified": True,
                                    "pre_sha256": _sha256(pre_src),
                                    "post_sha256": _sha256(adapted_src),
                                    "adapted_bytes_b64": _b64(adapted_src),
                                    "applied_rules": [
                                        "synthInstance.maxHeartbeats=80000"
                                    ],
                                    "diagnostics": [],
                                    "nanoda_only_divergences": [],
                                }
                            },
                        }
                    ),
                    "",
                )
            # Second pass MUST see the written-back Stock-compatible source on disk!
            assert staged_bytes == adapted_src.encode("utf-8")
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {
                                "name": "Submission.Helper",
                                "state": "built",
                                "messages": [],
                            }
                        ],
                        "files": [
                            {
                                "file": f"{stage_dir}/Submission/Helper.lean",
                                "status": "ok",
                                "clean": True,
                            }
                        ],
                        "scheme_c_results": {
                            "Submission.Helper": _nanoda_pass_row(
                                "Submission.Helper",
                                f"{stage_dir}/Submission/Helper.lean",
                                staged_bytes,
                            )
                        },
                    }
                ),
                "",
            )
        return ExecResult(0, "", "")

    ws = FakeEnvDriver(files=files, run=_run)
    plan = PlanStore()
    helper_node = plan.add_node(
        "lem1",
        title="Helper",
        statement="∀ n : Nat, n + 0 = n",
        node_class="NOVEL",
        lean_file="Submission/Helper.lean",
        lean_decl="helper_goal",
    )
    plan.add_node(
        "root",
        title="Root",
        statement="∀ n : Nat, n + 0 = n",
        node_class="TARGET",
        lean_file=ROOT,
        lean_decl="root_goal",
        deps=["lem1"],
    )
    verify_ds_types(plan)
    orig_type_sha = helper_node.type_sha

    engine = GradeEngine()
    engine.freeze_anchor(
        decl_name="helper_goal",
        lean_file="Submission/Helper.lean",
        signature="lemma helper_goal (n : Nat) : n + 0 = n",
    )

    client = SeeleClient(
        ws, endpoint="http://seele.example.invalid:29510", retry_delay_seconds=0.0
    )
    # Proof paths must never write back an adapted proof. Exercise the
    # existing diagnostic-only adaptation API separately.
    rejected = await heavy._build_node(helper_node, ws, client, plan, {})
    assert rejected.native_failed and not rejected.is_clean_kernel_proof
    assert await ws.read(helper_node.lean_file) == pre_src.encode()
    stock_passes = 0
    build_res = await client.build(helper_node.lean_file, stock=False)

    assert build_res.status == "ok"
    assert build_res.is_clean_kernel_proof is True
    assert stock_passes == 2
    assert build_res.adapted_files == {"Submission/Helper.lean": _sha256(adapted_src)}
    assert (await ws.read("Submission/Helper.lean")).decode("utf-8") == adapted_src
    assert helper_node.type_sha == orig_type_sha
    verified = await heavy._verify_on_disk_file_anchors(
        "Submission/Helper.lean",
        workspace=ws,
        grade_engine=engine,
        require_present=True,
    )
    assert "helper_goal" in verified


@pytest.mark.parametrize(
    ("bad_adapted", "reason_substr"),
    [
        (
            "lemma helper_goal (n : Nat) : n + 0 = n := by sorry\n",
            "forbidden token 'sorry'",
        ),
        (
            "lemma helper_goal (n : Nat) : n + 0 = n := by native_decide\n",
            "forbidden token 'native_decide'",
        ),
        (
            "axiom magic : ∀ n : Nat, n + 0 = n\nlemma helper_goal (n : Nat) : n + 0 = n := magic n\n",
            "forbidden token 'axiom'",
        ),
        (
            "unsafe def bad : Nat := 0\nlemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            "forbidden token 'unsafe'",
        ),
        (
            "set_option maxHeartbeats 0 in\nlemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            "unbounded maxHeartbeats 0",
        ),
        (
            "set_option debug.skipKernelTC true in\nlemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            "set_option debug.*",
        ),
        (
            "import LeanPool.Cheat\nlemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            "LeanPool",
        ),
        (
            "lemma helper_goal (n : Nat) : True := trivial\n",
            "modified declaration header or type_sha",
        ),
        (
            "private lemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            "modified declaration header or type_sha",
        ),
    ],
)
async def test_check2_adapted_pass_rejects_unsound_or_signature_drifted_writeback(
    bad_adapted: str, reason_substr: str
) -> None:
    """Any `adapted_pass` with forbidden tokens or signature/`type_sha` drift is rejected without touching disk."""
    pre_src = "lemma helper_goal (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    target = "Submission/Helper.lean"

    def _run(cmd: Any, _env: Any) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        if "seele-stock-check" in argv:
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {
                                "name": "Submission.Helper",
                                "state": "built",
                                "messages": [],
                            }
                        ],
                        "files": [{"file": target, "status": "ok", "clean": True}],
                        "scheme_c_results": {
                            "Submission.Helper": {
                                "module": "Submission.Helper",
                                "file": target,
                                "status": "adapted_pass",
                                "source_modified": True,
                                "stock_verified": True,
                                "pre_sha256": _sha256(pre_src),
                                "post_sha256": _sha256(bad_adapted),
                                "adapted_bytes_b64": _b64(bad_adapted),
                                "applied_rules": ["adapter"],
                                "diagnostics": [],
                                "nanoda_only_divergences": [],
                            }
                        },
                    }
                ),
                "",
            )
        return ExecResult(
            0,
            json.dumps(
                {
                    "status": "ok",
                    "modules": [
                        {"name": "Submission.Helper", "state": "built", "messages": []}
                    ],
                    "files": [{"file": target, "status": "ok", "clean": True}],
                }
            ),
            "",
        )

    ws = FakeEnvDriver(files={target: pre_src.encode("utf-8")}, run=_run)
    client = SeeleClient(
        ws, endpoint="tcp://seele.example.invalid:29511", stock_compat="scheme_c_v3"
    )
    res = await client.build(target)

    assert res.status == "failed"
    assert res.is_clean_kernel_proof is False
    assert res.error_kind == "verdict"
    assert reason_substr in (res.error or "")
    # On-disk source MUST remain untouched!
    assert (await ws.read(target)).decode("utf-8") == pre_src
    assert ds_type_sha("lemma helper_goal (n : Nat) : n + 0 = n") != ds_type_sha(
        "lemma helper_goal (n : Nat) : True"
    )


async def test_check2_adapted_pass_rolls_back_on_failed_second_pass_and_blocks_protected_or_symlink(
    tmp_path: Path,
) -> None:
    """Writeback rolls back to original bytes if Pass 2 is not `native_pass`, and refuses protected/symlink targets."""
    pre_src = "theorem t : 1 + 1 = 2 := by decide\n"
    adapted_src = (
        "set_option maxHeartbeats 400000 in\ntheorem t : 1 + 1 = 2 := by decide\n"
    )
    target = "MerLean/Main.lean"
    calls = 0

    def _run_rollback(cmd: Any, _env: Any) -> ExecResult:
        nonlocal calls
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        if "seele-stock-check" in argv:
            calls += 1
            # Pass 1 and Pass 2 both return `adapted_pass` -> Pass 2 is NOT `native_pass`!
            cur = adapted_src if calls > 1 else pre_src
            nxt = adapted_src + "\n" if calls > 1 else adapted_src
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {"name": "MerLean.Main", "state": "built", "messages": []}
                        ],
                        "files": [{"file": target, "status": "ok", "clean": True}],
                        "scheme_c_results": {
                            "MerLean.Main": {
                                "module": "MerLean.Main",
                                "file": target,
                                "status": "adapted_pass",
                                "source_modified": True,
                                "stock_verified": True,
                                "pre_sha256": _sha256(cur),
                                "post_sha256": _sha256(nxt),
                                "adapted_bytes_b64": _b64(nxt),
                                "applied_rules": ["maxHeartbeats=400000"],
                                "diagnostics": [],
                                "nanoda_only_divergences": [],
                            }
                        },
                    }
                ),
                "",
            )
        return ExecResult(
            0,
            json.dumps(
                {
                    "status": "ok",
                    "modules": [
                        {"name": "MerLean.Main", "state": "built", "messages": []}
                    ],
                    "files": [{"file": target, "status": "ok", "clean": True}],
                }
            ),
            "",
        )

    ws = FakeEnvDriver(files={target: pre_src.encode("utf-8")}, run=_run_rollback)
    client = SeeleClient(
        ws, endpoint="tcp://seele.example.invalid:29512", stock_compat="scheme_c_v3"
    )
    res = await client.build(target)

    assert res.status == "failed"
    assert res.error_kind == "verdict"
    assert "rolled back" in (res.error or "")
    assert calls == 2
    assert (await ws.read(target)).decode("utf-8") == pre_src

    # Also verify protected `Solution.lean` writeback and symlink writeback are strictly refused!
    sol_orig = "import Submission\n"
    sol_adapted = "import Submission\n-- touched\n"
    ws_sol = FakeEnvDriver(
        files={
            "lakefile.toml": b'name = "p"\n',
            "Submission.lean": b"theorem r : True := trivial\n",
            "Solution.lean": sol_orig.encode("utf-8"),
        },
        run=lambda cmd, _e: ExecResult(
            0,
            json.dumps(
                {
                    "status": "ok",
                    "clean": True,
                    "modules": [
                        {"name": "Submission", "state": "built", "messages": []},
                        {"name": "Solution", "state": "built", "messages": []},
                    ],
                    "files": [
                        {"file": "Submission.lean", "status": "ok", "clean": True},
                        {"file": "Solution.lean", "status": "ok", "clean": True},
                    ],
                    **(
                        {
                            "scheme_c_results": {
                                "Submission": _nanoda_pass_row(
                                    "Submission", "Submission.lean"
                                ),
                                "Solution": {
                                    "module": "Solution",
                                    "file": "Solution.lean",
                                    "status": "adapted_pass",
                                    "source_modified": True,
                                    "stock_verified": True,
                                    "pre_sha256": _sha256(sol_orig),
                                    "post_sha256": _sha256(sol_adapted),
                                    "adapted_bytes_b64": _b64(sol_adapted),
                                    "diagnostics": [],
                                    "nanoda_only_divergences": [],
                                },
                            }
                        }
                        if "seele-stock-check"
                        in (list(cmd.argv) if hasattr(cmd, "argv") else list(cmd))
                        else {}
                    ),
                }
            ),
            "",
        ),
    )
    res_sol = await SeeleClient(
        ws_sol, endpoint="tcp://seele.example.invalid:29513", stock_compat="scheme_c_v3"
    ).build("Submission.lean")
    assert res_sol.status == "failed"
    assert "protected" in (res_sol.error or "")
    assert (await ws_sol.read("Solution.lean")).decode("utf-8") == sol_orig

    # Symlink check on real filesystem workdir
    real_target = tmp_path / "outside.lean"
    real_target.write_text(pre_src, encoding="utf-8")
    ws_dir = tmp_path / "ws"
    (ws_dir / "MerLean").mkdir(parents=True)
    (ws_dir / "MerLean" / "Main.lean").symlink_to(real_target)
    ws_sym = FakeEnvDriver(files={target: pre_src.encode("utf-8")}, run=_run_rollback)
    ws_sym.workdir = str(ws_dir)  # type: ignore[attr-defined]
    res_sym = await SeeleClient(
        ws_sym, endpoint="tcp://seele.example.invalid:29514", stock_compat="scheme_c_v3"
    ).build(target)
    assert res_sym.status == "failed"
    assert "protected or unsafe" in (res_sym.error or "")


async def test_check2_rejects_empty_scheme_c_results_and_missing_stock_verified() -> (
    None
):
    """`status: ok` with empty `scheme_c_results: {}` or `stock_verified: None` must fail closed."""
    target = "A.lean"

    for bad_stock_payload, expected_kind in [
        ({}, "infra"),
        (
            {
                "A": {
                    "module": "A",
                    "file": target,
                    "status": "native_pass",
                    "source_modified": False,
                    "stock_verified": None,
                }
            },
            "verdict",
        ),
    ]:
        ws = FakeEnvDriver(
            run=make_seele_handler(
                stock_responses=[
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [{"name": "A", "state": "built", "messages": []}],
                        "files": [{"file": target, "status": "ok", "clean": True}],
                        "scheme_c_results": bad_stock_payload,
                    }
                ]
            )
        )
        client = SeeleClient(
            ws,
            endpoint="http://seele.example.invalid:29515",
            max_infra_retries=1,
            retry_delay_seconds=0.0,
        )
        res = await client.build(target)
        assert res.status == "failed"
        assert res.is_clean_kernel_proof is False
        assert res.error_kind == expected_kind


# ---------------------------------------------------------------------------
# Check #3: `stock_compat="auto"` Across All Live Endpoint Schemes
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("raw_spec", "expected_cli_prefix"),
    [
        ("http://seele.example.invalid:29520", "tcp://seele.example.invalid:29520"),
        (
            "http://seele.example.invalid:29520/openrpc",
            "tcp://seele.example.invalid:29520",
        ),
        ("http://[::1]:29521/rpc", "tcp://[::1]:29521"),
        ("ws://seele.example.invalid:29522/ws", "tcp://seele.example.invalid:29522"),
        ("https://seele.example.invalid:8443/rpc", "tcp://127.0.0.1:"),
        ("wss://seele.example.invalid:8443/ws", "tcp://127.0.0.1:"),
        ("tcp://seele.example.invalid:29523", "tcp://seele.example.invalid:29523"),
        ("unix:///run/seele-test.sock", "unix:///run/seele-test.sock"),
        (
            "http://seele.example.invalid:29524,ws://seele.example.invalid:29525/rpc",
            "tcp://seele.example.invalid:29524,tcp://seele.example.invalid:29525",
        ),
    ],
)
async def test_check3_auto_enables_scheme_c_for_all_live_endpoint_urls(
    raw_spec: str,
    expected_cli_prefix: str,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`stock_compat='auto'` enables `scheme_c_v3` and normalizes HTTP/WS/TLS endpoints."""
    monkeypatch.delenv("SEELE_STOCK_COMPAT", raising=False)
    monkeypatch.delenv("SEELE_ENDPOINT", raising=False)

    ws = FakeEnvDriver(run=make_seele_handler())
    async with open_seele(ws, seele_endpoint=raw_spec) as client:
        assert client.effective_stock_compat == "scheme_c_v3"
        assert client.endpoint.startswith(expected_cli_prefix)
        env_assign = client.shell_env_assignment()
        assert env_assign.startswith("SEELE_ENDPOINT=")
        assert "SEELE_STOCK_COMPAT=scheme_c_v3" in env_assign

    # Also test `@<endpoint_file>` containing an `http://` URL!
    ep_file = tmp_path / "http.endpoint"
    ep_file.write_text("http://seele.example.invalid:39876/rpc\n", encoding="utf-8")
    async with open_seele(ws, seele_endpoint=f"@{ep_file}") as file_client:
        assert file_client.effective_stock_compat == "scheme_c_v3"
        assert file_client.endpoint == "tcp://seele.example.invalid:39876"

    # Also test `@service:custom` returning an `http://` bridge URL!
    class _FakeSvc:
        def __init__(self, name: str) -> None:
            self.endpoint = "http://seele.example.invalid:41998/rpc"

        async def __aenter__(self) -> _FakeSvc:
            return self

        async def __aexit__(self, *_: object) -> None:
            return None

    fake_pkg = types.ModuleType("hmzprover")
    fake_svc_pkg = types.ModuleType("hmzprover.seele_service")
    fake_client_mod = types.ModuleType("hmzprover.seele_service.client")
    fake_client_mod.SeeleServiceSession = _FakeSvc  # type: ignore[attr-defined]
    monkeypatch.setitem(sys.modules, "hmzprover", fake_pkg)
    monkeypatch.setitem(sys.modules, "hmzprover.seele_service", fake_svc_pkg)
    monkeypatch.setitem(sys.modules, "hmzprover.seele_service.client", fake_client_mod)

    async with open_seele(ws, seele_endpoint="@service:custom") as svc_client:
        assert svc_client.effective_stock_compat == "scheme_c_v3"
        assert svc_client.endpoint == "tcp://seele.example.invalid:41998"


async def test_check3_offline_stub_falls_back_only_on_auto_and_tls_bridge_forwards(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Offline `rc=204` stubs skip only under `auto`, fail closed under explicit `scheme_c_v3`."""
    ws = FakeEnvDriver(run=make_seele_handler(stock_responses=None))
    auto_client = SeeleClient(
        ws, endpoint="http://seele.example.invalid:29530", stock_compat="auto"
    )
    assert auto_client.effective_stock_compat == "scheme_c_v3"
    ok_auto = await auto_client.build("M.lean")
    assert ok_auto.is_clean_kernel_proof is True

    strict_client = SeeleClient(
        ws, endpoint="http://seele.example.invalid:29530", stock_compat="scheme_c_v3"
    )
    fail_strict = await strict_client.build("M.lean")
    assert fail_strict.status == "failed"
    assert fail_strict.error_kind == "infra"

    # Verify `_LocalTlsBridge` forwards bidirectional stream traffic cleanly.
    upstream = await asyncio.start_server(
        lambda r, w: _echo_once(r, w), host="127.0.0.1", port=0
    )
    up_port = int(upstream.sockets[0].getsockname()[1])

    orig_open_conn = asyncio.open_connection

    async def _plain_open_conn(host: str, port: int, **_kw: Any) -> Any:
        return await orig_open_conn(host, port)

    monkeypatch.setattr(asyncio, "open_connection", _plain_open_conn)
    try:
        async with _LocalTlsBridge("127.0.0.1", up_port) as bridge:
            assert bridge.endpoint.startswith("tcp://127.0.0.1:")
            b_port = int(bridge.endpoint.rsplit(":", 1)[1])
            reader, writer = await orig_open_conn("127.0.0.1", b_port)
            writer.write(b"ping-seele\n")
            await writer.drain()
            reply = await reader.readline()
            assert reply == b"pong:ping-seele\n"
            writer.close()
            await writer.wait_closed()
    finally:
        upstream.close()
        await upstream.wait_closed()


async def _echo_once(
    reader: asyncio.StreamReader, writer: asyncio.StreamWriter
) -> None:
    line = await reader.readline()
    writer.write(b"pong:" + line)
    await writer.drain()
    writer.close()
    await writer.wait_closed()


# ---------------------------------------------------------------------------
# Check #4: Final `Solution.lean` + Transitive `Submission/*.lean` + `nanoda` Root Gate
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "failure_mode", ["nanoda_fail_solution", "nanoda_missing", "ok"]
)
async def test_check4_heavy_root_requires_solution_and_transitive_modules_pass_nanoda(
    failure_mode: str,
) -> None:
    """`heavy` marks `root` PROVED iff `Solution.lean` + `Submission.lean` + transitive `Submission/*.lean` pass Stock Lean + `nanoda`."""
    flow = loaded("heavy")

    lakefile_toml = (
        'name = "merlean_root_gate"\n'
        'defaultTargets = ["Challenge", "Solution", "Submission"]\n\n'
        '[[lean_lib]]\nname = "ChallengeDeps"\n\n'
        '[[lean_lib]]\nname = "Challenge"\n\n'
        '[[lean_lib]]\nname = "Submission"\nglobs = ["Submission.*"]\n\n'
        '[[lean_lib]]\nname = "Solution"\n'
    )
    files: dict[str, bytes] = {
        "lakefile.toml": lakefile_toml.encode("utf-8"),
        "lean-toolchain": b"leanprover/lean4:v4.28.0\n",
        "ChallengeDeps.lean": b"def kZero : Nat := 0\n",
        # Immutable Challenge template retains `sorry` and MUST be excluded from staging!
        "Challenge.lean": b"import ChallengeDeps\ntheorem root_thm : kZero = 0 := by sorry\n",
        "Submission/Leaf.lean": b"import ChallengeDeps\nlemma leaf_lem : kZero = 0 := rfl\n",
        "Submission/Mid.lean": b"import Submission.Leaf\nlemma mid_lem : kZero = 0 := leaf_lem\n",
        "Submission.lean": b"import Submission.Mid\ntheorem root_thm : kZero = 0 := mid_lem\n",
        "Solution.lean": b"import ChallengeDeps\nimport Submission\ntheorem verify_root : kZero = 0 := root_thm\n",
    }

    staged_root_snapshots: list[set[str]] = []
    root_env_maps: list[dict[str, str]] = []

    async def _run_handler(cmd: Any, env: Any) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        env_map = _extract_env_map(argv)
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]

        if sub[:2] == ["rm", "-rf"]:
            stage_dir = sub[-1].rstrip("/")
            if stage_dir in env.files or any(
                k.startswith(stage_dir + "/") for k in env.files
            ):
                await env.remove(stage_dir)
            return ExecResult(0, "", "")

        if sub[:2] == ["seele", "search"]:
            return ExecResult(0, json.dumps({"results": []}), "")

        if sub[:2] == ["seele", "build"]:
            return ExecResult(
                1,
                json.dumps(
                    {
                        "status": "failed",
                        "modules": [
                            {
                                "name": "ChallengeDeps",
                                "state": "cached",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Leaf",
                                "state": "built",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Mid",
                                "state": "built",
                                "messages": [],
                            },
                            {"name": "Submission", "state": "built", "messages": []},
                            {"name": "Solution", "state": "built", "messages": []},
                            {
                                "name": "Challenge",
                                "state": "built",
                                "messages": [
                                    {
                                        "severity": "warning",
                                        "file": "Challenge.lean",
                                        "line": 2,
                                        "column": 33,
                                        "text": "declaration uses 'sorry'",
                                    }
                                ],
                            },
                        ],
                        "files": [
                            {
                                "file": "Submission/Leaf.lean",
                                "status": "ok",
                                "clean": True,
                            },
                            {
                                "file": "Submission/Mid.lean",
                                "status": "ok",
                                "clean": True,
                            },
                            {"file": "Submission.lean", "status": "ok", "clean": True},
                            {"file": "Solution.lean", "status": "ok", "clean": True},
                            {"file": "Challenge.lean", "status": "ok", "clean": False},
                        ],
                    }
                ),
                "",
            )

        if "seele-stock-check" in sub:
            stage_dir = sub[-2]
            staged_rel = {
                k.removeprefix(stage_dir + "/")
                for k in env.files
                if k.startswith(stage_dir + "/")
            }
            if "Solution.lean" not in staged_rel:
                # Non-root helper node check
                mod_files = [
                    r
                    for r in staged_rel
                    if r.endswith(".lean") and r != "ChallengeDeps.lean"
                ]
                sc = {
                    f.removesuffix(".lean").replace("/", "."): _nanoda_pass_row(
                        f.removesuffix(".lean").replace("/", "."),
                        f"{stage_dir}/{f}",
                        env.files[f"{stage_dir}/{f}"],
                    )
                    for f in mod_files
                }
                return ExecResult(
                    0,
                    json.dumps(
                        {
                            "status": "ok",
                            "clean": True,
                            "modules": [
                                {"name": m, "state": "built", "messages": []}
                                for m in sc
                            ],
                            "files": [
                                {
                                    "file": f"{stage_dir}/{f}",
                                    "status": "ok",
                                    "clean": True,
                                }
                                for f in mod_files
                            ],
                            "scheme_c_results": sc,
                        }
                    ),
                    "",
                )

            assert sub[-1] == "1"  # force a fresh NanoDa verdict
            staged_root_snapshots.append(staged_rel)
            root_env_maps.append(env_map)

            sol_row = _nanoda_pass_row(
                "Solution",
                f"{stage_dir}/Solution.lean",
                env.files[f"{stage_dir}/Solution.lean"],
            )
            if failure_mode == "nanoda_fail_solution":
                sol_row["nanoda_verified"] = False
                sol_row["nanoda_check"] = {"verdict": "fail", "returncode": 1}
                sol_row["nanoda_only_divergences"] = [
                    "kernel type mismatch in Solution"
                ]
            elif failure_mode == "nanoda_missing":
                sol_row.pop("nanoda_verified", None)
                sol_row.pop("nanoda_check", None)

            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {
                                "name": "ChallengeDeps",
                                "state": "cached",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Leaf",
                                "state": "built",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Mid",
                                "state": "built",
                                "messages": [],
                            },
                            {"name": "Submission", "state": "built", "messages": []},
                            {"name": "Solution", "state": "built", "messages": []},
                        ],
                        "files": [
                            {
                                "file": f"{stage_dir}/Submission/Leaf.lean",
                                "status": "ok",
                                "clean": True,
                            },
                            {
                                "file": f"{stage_dir}/Submission/Mid.lean",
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
                            "Submission.Leaf": _nanoda_pass_row(
                                "Submission.Leaf",
                                f"{stage_dir}/Submission/Leaf.lean",
                                env.files[f"{stage_dir}/Submission/Leaf.lean"],
                            ),
                            "Submission.Mid": _nanoda_pass_row(
                                "Submission.Mid",
                                f"{stage_dir}/Submission/Mid.lean",
                                env.files[f"{stage_dir}/Submission/Mid.lean"],
                            ),
                            "Submission": _nanoda_pass_row(
                                "Submission",
                                f"{stage_dir}/Submission.lean",
                                env.files[f"{stage_dir}/Submission.lean"],
                            ),
                            "Solution": sol_row,
                        },
                    }
                ),
                "",
            )

        return ExecResult(0, "", "")

    spec = FormalizationSpec(
        target_id="root",
        target_file="Submission.lean",
        target_decl="root_thm",
        target_signature="theorem root_thm : kZero = 0",
        nodes=[
            PlanNodeSpec(
                id="mid",
                title="Mid",
                statement="kZero = 0",
                node_class="NOVEL",
                lean_file="Submission/Mid.lean",
                lean_decl="mid_lem",
                deps=[],
            ),
            PlanNodeSpec(
                id="root",
                title="Root Goal",
                statement="kZero = 0",
                node_class="TARGET",
                lean_file="Submission.lean",
                lean_decl="root_thm",
                deps=["mid"],
            ),
        ],
    )

    ws = FakeEnvDriver(files=dict(files), run=_run_handler)
    with (
        nullcontext()
        if failure_mode == "ok"
        else pytest.raises(heavy.NativeVerificationError)
    ):
        res = await run_fake(
            flow,
            "Prove kZero = 0.",
            agents={
                "planner": FakeAgentDriver(
                    reply=lambda p, **_kw: (
                        spec.model_dump_json()
                        if ("DECOMPOSE" in p or "FORMAL" in p)
                        else "NL proof."
                    )
                ),
                "explorer": FakeAgentDriver(
                    reply=RoutePitch(
                        angle="algebraic-identity",
                        route="rfl",
                        representation="Nat",
                        skeleton=["rfl"],
                        viability="strong",
                    ).model_dump_json()
                ),
                "prover": FakeAgentDriver(
                    reply=CompileFixReport(
                        file="Submission.lean",
                        decl="root_thm",
                        result="clean",
                        summary="Done.",
                        signature="theorem root_thm : kZero = 0",
                    ).model_dump_json()
                ),
                "auditor": FakeAgentDriver(
                    reply=AuditVerdict(
                        lens="audit", passed=True, summary="Valid."
                    ).model_dump_json()
                ),
            },
            local=ws,
            params={
                "seele_endpoint": "http://seele.example.invalid:29540",
                "angles": "algebraic-identity",
                "max_compile_attempts": 1,
            },
        )

    assert staged_root_snapshots, "root staging must have run"
    snap = staged_root_snapshots[0]
    assert "Challenge.lean" not in snap
    assert {
        "ChallengeDeps.lean",
        "Submission/Leaf.lean",
        "Submission/Mid.lean",
        "Submission.lean",
        "Solution.lean",
    }.issubset(snap)
    assert root_env_maps[0].get("SEELE_CHECK_NANODA") == "1"
    assert (
        root_env_maps[0].get("SEELE_STOCK_MODULES")
        == "Solution,Submission,Submission.Leaf,Submission.Mid"
    )

    saved_plan = await PlanStore.load_from_env(ws, heavy.PLAN_STORE_PATH)
    if failure_mode == "ok":
        assert res["cone_proved"] is True
        assert res["grade"] == "GOLD"
        assert saved_plan.get_node("root").status == "PROVED"
    else:
        assert not saved_plan.is_cone_proved("root")
        assert GradeRecord.model_validate_json(
            ws.text(heavy.GRADE_RECORD_PATH)
        ).grade not in {"GOLD", "SILVER"}
        assert saved_plan.get_node("root").status == "FAILED"


@pytest.mark.parametrize("nanoda_ok", [False, True])
async def test_check4_lite_lake_root_certificate_verifies_solution_and_nanoda(
    nanoda_ok: bool,
) -> None:
    """`lite` with `certificate_file='Submission.lean'` requires `Solution.lean` + transitive `Submission/*` to pass Stock Lean + `nanoda`."""
    flow = loaded("lite")
    files: dict[str, bytes] = {
        "lakefile.toml": (
            b'name = "lite_lake"\n'
            b'defaultTargets = ["Challenge", "Solution", "Submission"]\n\n'
            b'[[lean_lib]]\nname = "ChallengeDeps"\n\n'
            b'[[lean_lib]]\nname = "Challenge"\n\n'
            b'[[lean_lib]]\nname = "Submission"\nglobs = ["Submission.*"]\n\n'
            b'[[lean_lib]]\nname = "Solution"\n'
        ),
        "lean-toolchain": b"leanprover/lean4:v4.28.0\n",
        "ChallengeDeps.lean": b"def z : Nat := 0\n",
        "Challenge.lean": b"import ChallengeDeps\ntheorem main_t : z = 0 := by sorry\n",
        "Submission/Aux.lean": b"import ChallengeDeps\nlemma aux_t : z = 0 := rfl\n",
        "Submission.lean": b"import Submission.Aux\ntheorem main_t : z = 0 := aux_t\n",
        "Solution.lean": b"import ChallengeDeps\nimport Submission\ntheorem sol_t : z = 0 := main_t\n",
    }

    async def _run_handler(cmd: Any, env: Any) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        env_map = _extract_env_map(argv)
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]

        if sub[:2] == ["rm", "-rf"]:
            stage_dir = sub[-1].rstrip("/")
            if stage_dir in env.files or any(
                k.startswith(stage_dir + "/") for k in env.files
            ):
                await env.remove(stage_dir)
            return ExecResult(0, "", "")

        if sub[:2] == ["seele", "search"]:
            return ExecResult(0, json.dumps({"results": []}), "")

        if sub[:2] == ["seele", "build"]:
            return ExecResult(
                1,
                json.dumps(
                    {
                        "status": "failed",
                        "modules": [
                            {
                                "name": "ChallengeDeps",
                                "state": "cached",
                                "messages": [],
                            },
                            {
                                "name": "Submission.Aux",
                                "state": "built",
                                "messages": [],
                            },
                            {"name": "Submission", "state": "built", "messages": []},
                            {"name": "Solution", "state": "built", "messages": []},
                            {"name": "Challenge", "state": "built", "messages": []},
                        ],
                        "files": [
                            {
                                "file": "Submission/Aux.lean",
                                "status": "ok",
                                "clean": True,
                            },
                            {"file": "Submission.lean", "status": "ok", "clean": True},
                            {"file": "Solution.lean", "status": "ok", "clean": True},
                            {"file": "Challenge.lean", "status": "ok", "clean": False},
                        ],
                    }
                ),
                "",
            )

        if "seele-stock-check" in sub:
            assert env_map.get("SEELE_CHECK_NANODA") == "1"
            assert sub[-1] == "1"  # force a fresh NanoDa verdict
            stage_dir = sub[-2]
            assert f"{stage_dir}/Challenge.lean" not in env.files
            sol_row = _nanoda_pass_row(
                "Solution",
                f"{stage_dir}/Solution.lean",
                env.files[f"{stage_dir}/Solution.lean"],
            )
            if not nanoda_ok:
                sol_row["nanoda_verified"] = False
                sol_row["nanoda_check"] = {"verdict": "fail", "returncode": 1}
            return ExecResult(
                0,
                json.dumps(
                    {
                        "status": "ok",
                        "clean": True,
                        "modules": [
                            {
                                "name": "Submission.Aux",
                                "state": "built",
                                "messages": [],
                            },
                            {"name": "Submission", "state": "built", "messages": []},
                            {"name": "Solution", "state": "built", "messages": []},
                        ],
                        "files": [
                            {
                                "file": f"{stage_dir}/Submission/Aux.lean",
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
                            "Submission.Aux": _nanoda_pass_row(
                                "Submission.Aux",
                                f"{stage_dir}/Submission/Aux.lean",
                                env.files[f"{stage_dir}/Submission/Aux.lean"],
                            ),
                            "Submission": _nanoda_pass_row(
                                "Submission",
                                f"{stage_dir}/Submission.lean",
                                env.files[f"{stage_dir}/Submission.lean"],
                            ),
                            "Solution": sol_row,
                        },
                    }
                ),
                "",
            )

        return ExecResult(0, "", "")

    ws = FakeEnvDriver(files=files, run=_run_handler)
    with nullcontext() if nanoda_ok else pytest.raises(heavy.NativeVerificationError):
        res = await run_fake(
            flow,
            "Prove z = 0.",
            agents={
                "planner": FakeAgentDriver(reply="By rfl."),
                "explorer": FakeAgentDriver(
                    reply=RoutePitch(
                        angle="algebraic-identity",
                        route="z-rfl",
                        representation="Nat",
                        skeleton=["rfl"],
                        viability="strong",
                    ).model_dump_json()
                ),
                "auditor": FakeAgentDriver(
                    reply=AuditVerdict(
                        lens="skeptic", passed=True, summary="Valid."
                    ).model_dump_json()
                ),
                "prover": FakeAgentDriver(
                    reply=CompileFixReport(
                        file="Submission.lean",
                        decl="main_t",
                        result="clean",
                        summary="Done.",
                        signature="theorem main_t : z = 0",
                    ).model_dump_json()
                ),
            },
            local=ws,
            params={
                "seele_endpoint": "http://seele.example.invalid:29541",
                "certificate_file": "Submission.lean",
                "angles": "algebraic-identity",
            },
        )
    if nanoda_ok:
        assert res["certificate_passed"] is True
        assert res["grade"] == "SILVER"
    else:
        assert (
            GradeRecord.model_validate_json(ws.text(heavy.GRADE_RECORD_PATH)).grade
            == "BRONZE"
        )


def test_check4_stock_compat_py_script_wires_nanoda_and_modules_into_rpc_params(
    tmp_path: Path,
) -> None:
    """Execute `_STOCK_COMPAT_PY_SCRIPT` directly against a stub `seele` module to verify OpenRPC params."""
    stub_root = tmp_path / "stub_pkg"
    (stub_root / "seele" / "build").mkdir(parents=True)
    (stub_root / "seele" / "cluster").mkdir(parents=True)
    (stub_root / "seele" / "__init__.py").write_text("", encoding="utf-8")
    (stub_root / "seele" / "build" / "__init__.py").write_text("", encoding="utf-8")
    (stub_root / "seele" / "cluster" / "__init__.py").write_text("", encoding="utf-8")

    captured_file = tmp_path / "captured_params.json"
    (stub_root / "seele" / "cluster" / "api.py").write_text(
        'ENV_ACCOUNT = "SEELE_ACCOUNT"\n'
        "class RpcError(Exception):\n"
        "    def __init__(self, code, msg=''):\n"
        "        super().__init__(msg)\n"
        "        self.code = code\n",
        encoding="utf-8",
    )
    (stub_root / "seele" / "build" / "cli.py").write_text(
        "import json, os\n"
        "def _blob(path):\n"
        "    return ('project', b'archive-bytes')\n"
        "class _Client:\n"
        "    def call(self, method, params, on_notify=None):\n"
        "        with open(os.environ['CAPTURE_PATH'], 'w', encoding='utf-8') as fh:\n"
        "            json.dump({'method': method, 'params': params}, fh)\n"
        "        return {'status': 'ok', 'clean': True, 'scheme_c_results': {'Solution': {'status': 'native_pass'}}}\n"
        "    def close(self):\n"
        "        pass\n"
        "def _connect():\n"
        "    return _Client()\n"
        "def _route(c):\n"
        "    return c\n"
        "def _upload(c, data):\n"
        "    pass\n"
        "def reassemble(raw, parts):\n"
        "    return raw\n",
        encoding="utf-8",
    )

    env = dict(os.environ)
    env["PYTHONPATH"] = str(stub_root)
    env["CAPTURE_PATH"] = str(captured_file)
    env["SEELE_ACCOUNT"] = "acct-1"
    env["SEELE_CHECK_NANODA"] = "1"
    env["SEELE_STOCK_MODULES"] = "Solution,Submission,Submission.Aux"

    proc = subprocess.run(
        [sys.executable, "-c", _STOCK_COMPAT_PY_SCRIPT, ".", "1"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    captured = json.loads(captured_file.read_text(encoding="utf-8"))
    assert captured["method"] == "build.submit"
    params = captured["params"]
    assert params["stock_compat_mode"] == "scheme_c_v3"
    assert params["check_nanoda"] is True
    assert params["nanoda_mode"] == "auto_repair"
    assert params["proofcache"] is False
    assert params["force"] is True
    assert params["stock_compat_modules"] == [
        "Solution",
        "Submission",
        "Submission.Aux",
    ]
