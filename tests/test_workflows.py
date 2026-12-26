"""End-to-end deterministic run_fake tests for all six MerLean 2.0 flows."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest
from hmz.flows import ExecResult
from hmz.sdk.faking import FakeAgentDriver, FakeEnvDriver, run_fake

from _core.research_grade import GradeRecord
from tests.kit import loaded, make_seele_handler, native_response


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
        local=FakeEnvDriver(
            files={"MerLean/Certificate.lean": b""}, run=make_seele_handler()
        ),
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
        local=FakeEnvDriver(
            files={"MerLean/Main.lean": b"", "MerLean/Helper.lean": b""},
            run=make_seele_handler(build_responses=seele_responses),
        ),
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
        local=FakeEnvDriver(
            files={"MerLean/Main.lean": b"", "MerLean/Helper.lean": b""},
            run=make_seele_handler(),
        ),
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
    assert res["target_file"] == "MerLean/Statement.lean"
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
    paper = loaded("paper_writing")
    from _core.research_grade import GradePolicyError

    with pytest.raises(GradePolicyError, match="grade inflation"):
        await run_fake(
            paper,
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


async def test_prove_multiline_let_theorems_in_lake_project_and_disk_anchor_guard() -> (
    None
):
    starter = (
        "import Mathlib\n"
        "import ChallengeDeps\n"
        "namespace Submission\n"
        "theorem example_aux (A : Type*) [Inhabited A]\n"
        "    (X : Type*) :\n"
        "    let item : A := default\n"
        "    item = item := by\n"
        "  sorry\n"
        "theorem example_goal (B : Type*) [Inhabited B] :\n"
        "    True := by\n"
        "  sorry\n"
        "end Submission\n"
    )
    split_ok = {
        "status": "failed",
        "modules": [
            {
                "name": "Challenge",
                "state": "failed",
                "messages": [
                    {
                        "severity": "error",
                        "file": "Challenge.lean",
                        "pos": {"line": 10, "column": 2},
                        "text": "declaration uses 'sorry'",
                    }
                ],
            },
            {"name": "Submission", "state": "built", "messages": []},
            {"name": "Solution", "state": "built", "messages": []},
        ],
        "files": [
            {"file": "Challenge.lean", "status": "failed", "clean": False},
            {"file": "Submission.lean", "status": "ok", "clean": True},
            {"file": "Solution.lean", "status": "ok", "clean": True},
        ],
    }

    prover_turns = 0

    workspace = FakeEnvDriver(
        files={
            "lakefile.toml": 'name = "example_goal"\n',
            "Submission.lean": starter,
            "Solution.lean": "import Submission\n",
        },
        run=make_seele_handler(build_responses=[split_ok]),
    )

    async def _prover_reply(_prompt: str, **_kw: Any) -> str:
        nonlocal prover_turns
        prover_turns += 1
        await workspace.write(
            "Submission.lean", starter.replace("sorry", "trivial").encode()
        )
        assert "SEELE_ENV: SEELE_ENDPOINT=tcp://seele.example.invalid:41999" in _prompt
        assert "ALL_FROZEN_DECLS_IN_FILE:" in _prompt
        return _compile_fix_reply(
            file="Submission.lean",
            decl="example_aux",
            signature="",
        )

    res = await run_fake(
        loaded("prove"),
        "Prove both holes in Submission.lean",
        agents={
            "prover": FakeAgentDriver(reply=_prover_reply),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=workspace,
        params={
            "target_files": "Submission.lean",
            "seele_endpoint": "tcp://seele.example.invalid:41999",
        },
    )
    assert res["workflow"] == "prove"
    assert res["grade"] == "GOLD"
    assert res["all_proved"] is True
    assert prover_turns == 1

    # Tampering with an anchored declaration on disk raises AnchorMismatchError even if report.signature == "".
    from _core.research_grade import AnchorMismatchError, GradeEngine
    from _workflows.heavy import _extract_anchored_decls, _verify_on_disk_file_anchors

    class _StubFilesEnv:
        def __init__(self, content: str) -> None:
            self._content = content.encode("utf-8")

        async def read(self, _path: str) -> bytes:
            return self._content

        async def write(self, _path: str, data: bytes) -> None:
            self._content = data

    extracted = dict(_extract_anchored_decls(starter))
    assert "example_aux" in extracted
    assert "example_goal" in extracted

    tampered = starter.replace("item = item", "True")
    engine = GradeEngine()
    engine.freeze_anchor(
        decl_name="example_aux",
        lean_file="Submission.lean",
        signature=extracted["example_aux"],
    )
    with pytest.raises(AnchorMismatchError, match="signature drift"):
        await _verify_on_disk_file_anchors(
            "Submission.lean",
            workspace=_StubFilesEnv(tampered),
            grade_engine=engine,
            require_present=True,
        )


async def test_heavy_with_target_files_freezes_existing_decls_and_handles_qualified_spec() -> (
    None
):
    from _workflows.submission import ds_type_sha

    starter = (
        "import Mathlib\n"
        "namespace Submission\n"
        "theorem example_aux (A : Type*) [Inhabited A] : True := by\n"
        "  sorry\n"
        "theorem example_goal (A : Type*) [Inhabited A] (B : Type*) : True := by\n"
        "  sorry\n"
        "end Submission\n"
    )
    qualified_spec = _json_reply(
        {
            "target_id": "T_goal",
            "target_decl": "Submission.example_goal",
            "target_file": "Submission.lean",
            "target_signature": "theorem Submission.example_goal (A B : Type*) [Inhabited A] : True",
            "conditions": [],
            "nodes": [
                {
                    "id": "L_helper",
                    "title": "Helper",
                    "statement": "lemma helper_lem : True",
                    "lean_file": "Submission/Helpers.lean",
                    "lean_decl": "helper_lem",
                    "node_class": "ROUTINE",
                    "deps": [],
                },
                {
                    "id": "T_goal",
                    "title": "Example goal",
                    "statement": "theorem Submission.example_goal : True",
                    "lean_file": "Submission.lean",
                    "lean_decl": "Submission.example_goal",
                    "node_class": "TARGET",
                    "deps": ["L_helper"],
                },
            ],
        }
    )
    build_seq = [
        # L_helper builds cleanly while Submission.lean still has sorry
        {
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
                            "pos": {"line": 4, "column": 2},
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
        },
        # T_goal builds Submission.lean + Solution.lean cleanly
        {
            "status": "failed",
            "modules": [
                {"name": "Challenge", "state": "failed", "messages": []},
                {"name": "Submission.Helpers", "state": "cached", "messages": []},
                {"name": "Submission", "state": "built", "messages": []},
                {"name": "Solution", "state": "built", "messages": []},
            ],
            "files": [
                {"file": "Challenge.lean", "status": "failed", "clean": False},
                {"file": "Submission/Helpers.lean", "status": "ok", "clean": True},
                {"file": "Submission.lean", "status": "ok", "clean": True},
                {"file": "Solution.lean", "status": "ok", "clean": True},
            ],
        },
        # Final target_files verification build
        {
            "status": "failed",
            "modules": [
                {"name": "Challenge", "state": "failed", "messages": []},
                {"name": "Submission.Helpers", "state": "cached", "messages": []},
                {"name": "Submission", "state": "cached", "messages": []},
                {"name": "Solution", "state": "cached", "messages": []},
            ],
            "files": [
                {"file": "Challenge.lean", "status": "failed", "clean": False},
                {"file": "Submission/Helpers.lean", "status": "ok", "clean": True},
                {"file": "Submission.lean", "status": "ok", "clean": True},
                {"file": "Solution.lean", "status": "ok", "clean": True},
            ],
        },
    ]

    workspace = FakeEnvDriver(
        files={
            "lakefile.toml": 'name = "example_goal"\n',
            "Submission.lean": starter,
            "Solution.lean": "import Submission\n",
        },
        run=make_seele_handler(build_responses=build_seq),
    )

    async def solve(prompt: str, **_: Any) -> str:
        if "FILE: Submission/Helpers.lean" in prompt:
            await workspace.write(
                "Submission/Helpers.lean", b"lemma helper_lem : True := trivial\n"
            )
            return _compile_fix_reply(file="Submission/Helpers.lean", decl="helper_lem")
        text = (await workspace.read("Submission.lean")).decode()
        assert "import Submission.Helpers" in text
        await workspace.write(
            "Submission.lean", text.replace("sorry", "trivial").encode()
        )
        return _compile_fix_reply(
            file="Submission.lean",
            decl="Submission.example_goal",
            signature="paraphrased freeform signature in json",
        )

    res = await run_fake(
        loaded("heavy"),
        "Prove both holes in Submission.lean",
        agents={
            "planner": FakeAgentDriver(reply=qualified_spec),
            "prover": FakeAgentDriver(reply=solve),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=workspace,
        params={
            "angles": "algebraic-identity",
            "target_files": "Submission.lean",
            "seele_endpoint": "tcp://seele.example.invalid:41999",
        },
    )
    assert res["workflow"] == "heavy"
    assert res["grade"] == "GOLD"
    assert res["cone_proved"] is True
    saved = json.loads(workspace.text(".merlean/plan_store.json"))["nodes"]
    for node_id in ("L_helper", "T_goal"):
        assert saved[node_id]["type_sha"] == ds_type_sha(saved[node_id]["statement"])


async def test_concatenated_duplicate_json_and_retry_recovery_for_structured_outputs() -> (
    None
):
    from hmz.flows import OutputSchemaError
    from hmz.runtime.flowing.harnessing import read_shape

    from _workflows.schemas import (
        AuditVerdict,
        extract_structured_output,
        recover_structured_from_error,
    )

    long_summary = (
        "Cold-start faithfulness audit passed. All protected files match byte-for-byte, "
        + ("verified clean module; " * 20)
    )
    single_obj = json.dumps(
        {
            "lens": "faithfulness",
            "passed": True,
            "objections": [],
            "summary": long_summary,
            "conditions_detected": ["No extra hypotheses added."],
        }
    )
    concatenated = f"{single_obj}{single_obj}"

    # Direct extractor parses concatenated `{...}{...}` and prose with Lean `{...}` braces.
    direct = extract_structured_output(concatenated, AuditVerdict)
    assert direct is not None
    assert direct.lens == "faithfulness"
    assert direct.passed is True
    assert direct.conditions_detected == ["No extra hypotheses added."]

    prose_with_lean_braces = (
        'Checked `{P Q : C}` and seele `{"status": "ok"}` before concluding:\n'
        f"```json\n{single_obj}\n```{single_obj}"
    )
    from_prose = extract_structured_output(prose_with_lean_braces, AuditVerdict)
    assert from_prose is not None
    assert from_prose.passed is True

    # Exact hmz `read_shape` failure (>200 chars truncated in str(exc)) recovers from __cause__.
    with pytest.raises(OutputSchemaError) as exc_info:
        read_shape(concatenated, AuditVerdict)
    recovered = recover_structured_from_error(exc_info.value, AuditVerdict)
    assert recovered is not None
    assert recovered.lens == "faithfulness"
    assert recovered.passed is True
    assert recovered.summary == long_summary

    # Synthetic OutputSchemaError without __cause__ also recovers quoted JSON in str(exc).
    short_concat = '{"lens": "faithfulness", "passed": true}{"lens": "faithfulness", "passed": true}'
    synthetic_err = OutputSchemaError(
        f"the answer is not a AuditVerdict: {json.dumps(short_concat)}"
    )
    recovered_synth = recover_structured_from_error(synthetic_err, AuditVerdict)
    assert recovered_synth is not None
    assert recovered_synth.passed is True

    # End-to-end `heavy` flow: auditor emits concatenated `{...}{...}` and explorer needs 1 retry
    # from non-JSON prose -> fenced JSON, while pre-existing clean helper skips redundant prover turn.
    explorer_calls = 0

    def _flaky_explorer(_prompt: str, **_kw: Any) -> str:
        nonlocal explorer_calls
        explorer_calls += 1
        if explorer_calls == 1:
            return "Let me think aloud without emitting JSON yet."
        return f"```json\n{_route_pitch()}\n```"

    prover_files_seen: list[str] = []

    def _tracking_prover(prompt: str, **_kw: Any) -> str:
        for line in prompt.splitlines():
            if line.startswith("FILE: "):
                prover_files_seen.append(line.removeprefix("FILE: ").strip())
        return _compile_fix_reply(
            file="MerLean/Main.lean",
            decl="main_thm",
            signature="theorem main_thm (n : Nat) : n + 0 = n",
        )

    auditor_calls = 0

    def _concatenated_auditor(_prompt: str, **_kw: Any) -> str:
        nonlocal auditor_calls
        auditor_calls += 1
        return concatenated

    preexisting_helper = (
        "import Mathlib\nlemma helper (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    )
    res = await run_fake(
        loaded("heavy"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply=_formalization_spec()),
            "prover": FakeAgentDriver(reply=_tracking_prover),
            "explorer": FakeAgentDriver(reply=_flaky_explorer),
            "auditor": FakeAgentDriver(reply=_concatenated_auditor),
        },
        local=FakeEnvDriver(
            files={"MerLean/Helper.lean": preexisting_helper, "MerLean/Main.lean": b""},
            run=make_seele_handler(),
        ),
        params={"angles": "algebraic-identity"},
    )
    assert res["workflow"] == "heavy"
    assert res["grade"] == "GOLD"
    assert res["cone_proved"] is True
    assert res["audits_passed"] is True
    assert auditor_calls == 5
    assert explorer_calls == 2
    assert prover_files_seen == ["MerLean/Main.lean"]


async def test_parallel_dag_fastpath_first_completed_and_anti_copy_guards() -> None:
    import asyncio

    from _workflows.submission import imports, module_name

    # 6 pre-existing clean leaf modules + 4 prover leaf modules (including FastLeaf.lean)
    # + Mid.lean depending ONLY on FastLeaf.lean (must start before slow leaves finish!)
    # + Submission.lean root.
    preexisting_names = [f"Cached{i}" for i in range(6)]
    prover_leaf_names = [
        "SlowA",
        "SlowB",
        "SlowC",
        "FastLeaf",
    ]
    nodes: list[dict[str, Any]] = []
    initial_files: dict[str, str] = {
        "lakefile.toml": 'name = "example_goal"\n',
        "Submission.lean": "import Mathlib\ntheorem main_goal : True := by sorry\n",
        "Solution.lean": "import Submission\n",
    }
    all_helper_paths: list[str] = []
    for name in preexisting_names:
        decl = f"lem_{name.lower()}"
        path = f"Submission/{name}.lean"
        all_helper_paths.append(path)
        initial_files[path] = f"import Mathlib\nlemma {decl} : True := trivial\n"
        nodes.append(
            {
                "id": f"pre_{name.lower()}",
                "title": name,
                "statement": f"lemma {decl} : True",
                "lean_file": path,
                "lean_decl": decl,
                "node_class": "ROUTINE",
                "deps": [],
            }
        )
    for name in prover_leaf_names:
        decl = f"lem_{name.lower()}"
        path = f"Submission/{name}.lean"
        all_helper_paths.append(path)
        nodes.append(
            {
                "id": f"prv_{name.lower()}",
                "title": name,
                "statement": f"lemma {decl} : True",
                "lean_file": path,
                "lean_decl": decl,
                "node_class": "NOVEL",
                "deps": [],
            }
        )
    all_helper_paths.append("Submission/Mid.lean")
    nodes.append(
        {
            "id": "mid_after_fast",
            "title": "After FastLeaf",
            "statement": "lemma lem_mid : True",
            "lean_file": "Submission/Mid.lean",
            "lean_decl": "lem_mid",
            "node_class": "ROUTINE",
            "deps": ["prv_fastleaf"],
        }
    )
    all_dep_ids = [n["id"] for n in nodes]
    nodes.append(
        {
            "id": "T_goal",
            "title": "Main theorem",
            "statement": "theorem main_goal : True",
            "lean_file": "Submission.lean",
            "lean_decl": "main_goal",
            "node_class": "TARGET",
            "deps": all_dep_ids,
        }
    )
    spec_json = _json_reply(
        {
            "target_id": "T_goal",
            "target_decl": "main_goal",
            "target_file": "Submission.lean",
            "target_signature": "theorem main_goal : True",
            "conditions": [],
            "nodes": nodes,
        }
    )

    mixed_search_hits = [
        {
            "name": "ExampleGoal.cheating_hit",
            "module": "ExampleGoal.Solution",
            "source": "library",
            "signature": "theorem example_goal : True",
            "score": 0.99,
        },
        {
            "name": "Nat.helper",
            "module": "Mathlib.Data.Nat.Basic",
            "source": "mathlib",
            "signature": "lemma Nat.helper : True",
            "score": 0.92,
        },
    ]

    workspace: FakeEnvDriver

    async def _lake_run(cmd: Any, _env: Any = None) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]
        if "seele-stock-check" in argv:
            return native_response(argv, _env)
        if len(sub) >= 3 and sub[0] == "seele" and sub[1] == "manager":
            return (
                ExecResult(0, "listening on unix:///seele-test/seele.sock\n", "")
                if sub[2] == "start"
                else ExecResult(0, "stopped\n", "")
            )
        if len(sub) >= 3 and sub[0] == "seele" and sub[1] == "worker":
            return ExecResult(0, "ok\n", "")
        if len(sub) >= 2 and sub[0] == "seele" and sub[1] == "search":
            return ExecResult(0, json.dumps({"results": mixed_search_hits}), "")
        if len(sub) >= 2 and sub[0] == "seele" and sub[1] == "build":
            root_text = (await workspace.read("Submission.lean")).decode()
            root_imps = imports(root_text)
            attached = [p for p in all_helper_paths if module_name(p) in root_imps]
            root_clean = "sorry" not in root_text
            files = [{"file": p, "status": "ok", "clean": True} for p in attached] + [
                {"file": "Submission.lean", "status": "ok", "clean": root_clean},
                {"file": "Solution.lean", "status": "ok", "clean": root_clean},
                {"file": "Challenge.lean", "status": "failed", "clean": False},
            ]
            modules = [
                {"name": module_name(p), "state": "built", "messages": []}
                for p in attached
            ] + [
                {"name": "Submission", "state": "built", "messages": []},
                {"name": "Solution", "state": "built", "messages": []},
                {
                    "name": "Challenge",
                    "state": "failed",
                    "messages": [
                        {
                            "file": "Challenge.lean",
                            "severity": "error",
                            "text": "declaration uses sorry",
                        }
                    ],
                },
            ]
            return ExecResult(
                1,
                json.dumps(
                    {
                        "status": "failed",
                        "error_kind": "verdict",
                        "clean": False,
                        "modules": modules,
                        "files": files,
                    }
                ),
                "",
            )
        return ExecResult(0, "", "")

    workspace = FakeEnvDriver(files=initial_files, run=_lake_run)

    active_provers = 0
    max_concurrent_provers = 0
    event_log: list[str] = []
    slow_gate: asyncio.Event | None = None

    async def _concurrent_prover(prompt: str, **_kw: Any) -> str:
        nonlocal active_provers, max_concurrent_provers, slow_gate
        if slow_gate is None:
            slow_gate = asyncio.Event()
        assert "ANTI_SAME_PROBLEM_LEAN_GUARD:" in prompt
        assert "ExampleGoal.cheating_hit" not in prompt
        assert "Mathlib.Data.Nat.Basic" in prompt

        file_path = ""
        decl = ""
        for line in prompt.splitlines():
            if line.startswith("FILE: "):
                file_path = line.removeprefix("FILE: ").strip()
            elif line.startswith("DECL: "):
                decl = line.removeprefix("DECL: ").strip()

        active_provers += 1
        max_concurrent_provers = max(max_concurrent_provers, active_provers)
        event_log.append(f"start:{file_path}")
        try:
            if file_path == "Submission/FastLeaf.lean":
                await asyncio.sleep(0.01)
            elif file_path == "Submission/Mid.lean":
                slow_gate.set()
            elif file_path in {
                "Submission/SlowA.lean",
                "Submission/SlowB.lean",
                "Submission/SlowC.lean",
            }:
                await asyncio.wait_for(slow_gate.wait(), timeout=2.0)

            if file_path == "Submission.lean":
                cur = (await workspace.read("Submission.lean")).decode()
                await workspace.write(
                    "Submission.lean", cur.replace("sorry", "trivial").encode()
                )
            else:
                await workspace.write(
                    file_path,
                    f"import Mathlib\nlemma {decl} : True := trivial\n".encode(),
                )
            return _compile_fix_reply(
                file=file_path,
                decl=decl,
                signature="theorem main_goal : True" if decl == "main_goal" else "",
            )
        finally:
            event_log.append(f"done:{file_path}")
            active_provers -= 1

    res = await run_fake(
        loaded("heavy"),
        "Prove main_goal",
        agents={
            "planner": FakeAgentDriver(reply=spec_json),
            "prover": FakeAgentDriver(reply=_concurrent_prover),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=workspace,
        params={
            "angles": "algebraic-identity",
            "max_parallel_nodes": 8,
            "exclude_same_problem": "example_goal",
            "deny_paths": "/opt/sibling_workspace, ./Challenge.lean",
        },
    )
    assert res["workflow"] == "heavy"
    assert res["grade"] == "GOLD"
    assert res["cone_proved"] is True
    assert max_concurrent_provers >= 4
    assert event_log.index("start:Submission/Mid.lean") < event_log.index(
        "done:Submission/SlowA.lean"
    )
    for pre in preexisting_names:
        assert f"start:Submission/{pre}.lean" not in event_log
