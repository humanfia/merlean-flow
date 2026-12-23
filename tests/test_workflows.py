"""End-to-end deterministic run_fake tests for all six MerLean 2.0 flows."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest
from hmz.sdk.faking import FakeAgentDriver, FakeEnvDriver, run_fake

from _core.research_grade import GradePolicyError, GradeRecord
from tests.kit import loaded, make_seele_handler


def _json_reply(payload: dict[str, Any]) -> str:
    return json.dumps(payload)


def _route_pitch(route: str = "algebraic-route") -> str:
    return _json_reply(
        {
            "route": route,
            "angle": "algebraic-identity",
            "representation": "Rewrite sum as telescoping polynomial identity.",
            "skeleton": ["S1: base case", "S2: inductive step"],
            "weakest_step": "S2 boundary",
            "kill_test": "check n=1,2,3",
            "viability": "strong",
        }
    )


def _audit_verdict(passed: bool = True, conditions: list[str] | None = None) -> str:
    return _json_reply(
        {
            "lens": "full",
            "passed": passed,
            "objections": [] if passed else ["missing base case n=0"],
            "summary": "verified" if passed else "rejected",
            "conditions_detected": conditions or [],
        }
    )


def _formalization_spec() -> str:
    return _json_reply(
        {
            "target_id": "T_main",
            "target_decl": "main_thm",
            "target_file": "MerLean/Main.lean",
            "target_signature": "theorem main_thm (n : Nat) : n + 0 = n",
            "conditions": ["n : Nat"],
            "nodes": [
                {
                    "id": "L1",
                    "title": "Helper lemma",
                    "statement": "lemma helper (n : Nat) : n + 0 = n",
                    "lean_file": "MerLean/Helper.lean",
                    "lean_decl": "helper",
                    "node_class": "ROUTINE",
                    "deps": [],
                },
                {
                    "id": "T_main",
                    "title": "Main theorem",
                    "statement": "theorem main_thm (n : Nat) : n + 0 = n",
                    "lean_file": "MerLean/Main.lean",
                    "lean_decl": "main_thm",
                    "node_class": "TARGET",
                    "deps": ["L1"],
                },
            ],
        }
    )


def _compile_fix_reply(
    *,
    file: str = "MerLean/Main.lean",
    decl: str = "main_thm",
    signature: str = "",
) -> str:
    return _json_reply(
        {
            "file": file,
            "decl": decl,
            "result": "clean",
            "summary": "zero errors, zero warnings",
            "signature": signature,
        }
    )


async def test_lite_reaches_bronze_without_prover_and_silver_with_seele() -> None:
    # BRONZE: skeptic clears NL proof, no prover passed
    bronze_res = await run_fake(
        loaded("lite"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply="Complete NL proof by induction."),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        envs=None,
        local=FakeEnvDriver(),
        params={"angles": "algebraic-identity", "enable_seele_certificate": False},
    )
    assert bronze_res["workflow"] == "lite"
    assert bronze_res["grade"] == "BRONZE"
    assert bronze_res["skeptic_passed"] is True
    assert bronze_res["certificate_passed"] is False

    # SILVER: skeptic clears NL proof + clean Seele certificate (still never GOLD)
    silver_res = await run_fake(
        loaded("lite"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply="Complete NL proof by induction."),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
            "prover": FakeAgentDriver(
                reply=_compile_fix_reply(
                    file="MerLean/Certificate.lean", decl="cert_thm"
                )
            ),
        },
        local=FakeEnvDriver(run=make_seele_handler()),
        params={"angles": "algebraic-identity", "enable_seele_certificate": True},
    )
    assert silver_res["workflow"] == "lite"
    assert silver_res["grade"] == "SILVER"
    assert silver_res["certificate_passed"] is True


async def test_heavy_auto_research_reaches_gold_with_infra_retry() -> None:
    seele_responses = [
        # L1 attempt 1: transient infra fault -> automatically retried
        {
            "status": "failed",
            "modules": [{"name": "MerLean.Helper", "state": "infra", "messages": []}],
            "files": [{"file": "MerLean/Helper.lean", "status": "infra"}],
        },
        # L1 attempt 2: clean built
        {
            "status": "ok",
            "modules": [{"name": "MerLean.Helper", "state": "built", "messages": []}],
            "files": [{"file": "MerLean/Helper.lean", "status": "ok"}],
        },
        # T_main: clean cached + built
        {
            "status": "ok",
            "modules": [
                {"name": "MerLean.Helper", "state": "cached", "messages": []},
                {"name": "MerLean.Main", "state": "built", "messages": []},
            ],
            "files": [{"file": "MerLean/Main.lean", "status": "ok"}],
        },
    ]

    res = await run_fake(
        loaded("heavy"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply=_formalization_spec()),
            "prover": FakeAgentDriver(
                reply=_compile_fix_reply(
                    signature="theorem main_thm (n : Nat) : n + 0 = n"
                )
            ),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=FakeEnvDriver(run=make_seele_handler(build_responses=seele_responses)),
        params={"angles": "algebraic-identity, induction-recursion"},
    )
    assert res["workflow"] == "heavy"
    assert res["grade"] == "GOLD"
    assert res["cone_proved"] is True
    assert res["audits_passed"] is True
    assert len(res["routes_scouted"]) == 2


async def test_formalize_closes_dependency_cone_to_gold() -> None:
    res = await run_fake(
        loaded("formalize"),
        "Supplied paper proof of main_thm",
        agents={
            "planner": FakeAgentDriver(reply=_formalization_spec()),
            "prover": FakeAgentDriver(
                reply=_compile_fix_reply(
                    signature="theorem main_thm (n : Nat) : n + 0 = n"
                )
            ),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=FakeEnvDriver(run=make_seele_handler()),
    )
    assert res["workflow"] == "formalize"
    assert res["grade"] == "GOLD"
    assert res["cone_proved"] is True


async def test_prove_fills_sorry_while_preserving_frozen_anchor() -> None:
    lean_source = (
        "import Mathlib\ntheorem target_add_zero (n : Nat) : n + 0 = n := by\n  sorry\n"
    )
    res = await run_fake(
        loaded("prove"),
        "Fill sorry in MerLean/Target.lean",
        agents={
            "prover": FakeAgentDriver(
                reply=_compile_fix_reply(
                    file="MerLean/Target.lean",
                    decl="target_add_zero",
                    signature="theorem target_add_zero (n : Nat) : n + 0 = n",
                )
            ),
            "explorer": FakeAgentDriver(
                reply=_json_reply(
                    {
                        "topic": "unblock",
                        "answer": "use Nat.add_zero",
                        "confidence": "high",
                        "evidence": ["mathlib"],
                        "caveats": [],
                    }
                )
            ),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=FakeEnvDriver(
            files={"MerLean/Target.lean": lean_source},
            run=make_seele_handler(),
        ),
        params={"target_files": "MerLean/Target.lean"},
    )
    assert res["workflow"] == "prove"
    assert res["grade"] == "GOLD"
    assert res["all_proved"] is True


async def test_translate_is_explicitly_unproved_and_ungraded() -> None:
    sorry_ok_build = {
        "status": "ok",
        "modules": [
            {
                "name": "MerLean.Statement",
                "state": "built",
                "messages": [
                    {
                        "severity": "warning",
                        "file": "MerLean/Statement.lean",
                        "pos": {"line": 2, "column": 2},
                        "text": "declaration uses 'sorry'",
                    }
                ],
            }
        ],
        "files": [{"file": "MerLean/Statement.lean", "status": "ok"}],
    }
    res = await run_fake(
        loaded("translate"),
        "Every natural number n satisfies n + 0 = n.",
        agents={
            "planner": FakeAgentDriver(reply=_formalization_spec()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=FakeEnvDriver(run=make_seele_handler(build_responses=[sorry_ok_build])),
        params={"output_file": "MerLean/Statement.lean"},
    )
    assert res["workflow"] == "translate"
    assert res["grade"] == "UNGRADED"
    assert res["unproved"] is True
    assert res["typecheck_passed"] is True
    assert res["vacuity_audit_passed"] is True


async def test_paper_writing_compose_refine_audit_and_inflation_guard() -> None:
    recorded = GradeRecord(
        target_id="T_main",
        grade="SILVER",
        workflow="lite",
        conditions=["Hypothesis C"],
    )
    recorded.record_hash = recorded.compute_hash()
    grade_json = recorded.model_dump_json()

    # Compose v1 preserving SILVER + Hypothesis C
    compose_res = await run_fake(
        loaded("paper_writing"),
        "Draft manuscript",
        agents={
            "writer": FakeAgentDriver(
                reply=_json_reply(
                    {
                        "title": "On T_main",
                        "claimed_grade": "SILVER",
                        "claimed_conditions": ["Hypothesis C"],
                        "content": "\\section{Main} Assuming Hypothesis C...",
                        "changes_summary": "initial draft",
                    }
                )
            )
        },
        local=FakeEnvDriver(files={".merlean/grade_record.json": grade_json}),
        params={"mode": "compose", "version": 1},
    )
    assert compose_res["path"] == "paper/paper-v1.tex"
    assert compose_res["claimed_grade"] == "SILVER"

    # Refine v2
    refine_res = await run_fake(
        loaded("paper_writing"),
        "Polish exposition",
        agents={
            "writer": FakeAgentDriver(
                reply=_json_reply(
                    {
                        "title": "On T_main (v2)",
                        "claimed_grade": "SILVER",
                        "claimed_conditions": ["Hypothesis C"],
                        "content": "\\section{Main} Polished v2 assuming Hypothesis C...",
                        "changes_summary": "clarified notation",
                    }
                )
            )
        },
        local=FakeEnvDriver(
            files={
                ".merlean/grade_record.json": grade_json,
                "paper/paper-v1.tex": "\\section{Main} v1",
            }
        ),
        params={"mode": "refine", "version": 2},
    )
    assert refine_res["path"] == "paper/paper-v2.tex"

    # Read-only audit mode
    audit_res = await run_fake(
        loaded("paper_writing"),
        "Audit manuscript",
        agents={
            "writer": FakeAgentDriver(
                reply=_json_reply(
                    {
                        "passed": True,
                        "claimed_grade": "SILVER",
                        "claimed_conditions": ["Hypothesis C"],
                        "issues": [],
                        "summary": "grade and conditions accurately preserved",
                    }
                )
            )
        },
        local=FakeEnvDriver(
            files={
                ".merlean/grade_record.json": grade_json,
                "paper/paper-v2.tex": "\\section{Main} v2",
            }
        ),
        params={"mode": "audit", "version": 2},
    )
    assert audit_res["mode"] == "audit"
    assert audit_res["passed"] is True

    # Attempting to inflate SILVER -> GOLD raises GradePolicyError
    with pytest.raises(GradePolicyError, match="grade inflation"):
        await run_fake(
            loaded("paper_writing"),
            "Draft manuscript",
            agents={
                "writer": FakeAgentDriver(
                    reply=_json_reply(
                        {
                            "title": "Inflated",
                            "claimed_grade": "GOLD",
                            "claimed_conditions": ["Hypothesis C"],
                            "content": "Claiming GOLD improperly",
                        }
                    )
                )
            },
            local=FakeEnvDriver(files={".merlean/grade_record.json": grade_json}),
            params={"mode": "compose", "version": 1},
        )


async def test_lite_flow_resumability_with_journal(tmp_path: Path) -> None:
    journal = tmp_path / "lite.journal"
    first = await run_fake(
        loaded("lite"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply="Complete NL proof."),
            "explorer": FakeAgentDriver(reply=_route_pitch("route-a")),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        envs=None,
        local=FakeEnvDriver(),
        params={"angles": "algebraic-identity", "enable_seele_certificate": False},
        journal=journal,
    )
    assert first["grade"] == "BRONZE"
    assert journal.exists()

    # Resuming from the journal succeeds without re-scouting routes
    resumed = await run_fake(
        loaded("lite"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply="Complete NL proof."),
            "explorer": FakeAgentDriver(reply=_route_pitch("route-a")),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        envs=None,
        local=FakeEnvDriver(),
        params={"angles": "algebraic-identity", "enable_seele_certificate": False},
        journal=journal,
        resume=True,
    )
    assert resumed["grade"] == "BRONZE"
    assert resumed["route"] == "route-a"
