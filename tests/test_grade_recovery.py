"""Regression checks for DS grade selection when only helpers compile."""

from __future__ import annotations

import json
from typing import Any

import pytest
from hmz.sdk.faking import FakeAgentDriver, FakeEnvDriver, run_fake

from _core.research_grade import GradeEngine, GradePolicyError, GradeRecord
from _seele.runtime import SeeleBuildResult, SeeleModuleResult
from tests.kit import loaded, make_seele_handler
from tests.test_workflows import (
    _audit_verdict,
    _compile_fix_reply,
    _formalization_spec,
    _route_pitch,
)


def test_explicit_silver_still_requires_real_skeptic_evidence() -> None:
    engine = GradeEngine()
    engine.verify_seele_evidence(
        SeeleBuildResult(
            status="ok",
            modules=[SeeleModuleResult(name="MerLean.Helper", state="built")],
        )
    )
    with pytest.raises(GradePolicyError, match="skeptic_audit"):
        engine.record_grade(target_id="root", grade="SILVER", workflow="heavy")


@pytest.mark.parametrize(
    "modules", [[], [SeeleModuleResult(name="Submission", state="failed")]]
)
def test_ok_status_alone_cannot_certify_a_grade(
    modules: list[SeeleModuleResult],
) -> None:
    engine = GradeEngine()
    engine.record_audit_evidence(kind="skeptic_audit", passed=True, summary="ok")
    ev = engine.verify_seele_evidence(SeeleBuildResult(status="ok", modules=modules))
    assert not ev.passed
    with pytest.raises(GradePolicyError, match="seele_build"):
        engine.record_grade(target_id="root", grade="SILVER", workflow="heavy")


@pytest.mark.parametrize(
    ("root_ok", "failed_lens", "expected"),
    [
        (False, "all", "UNGRADED"),  # DS: child success, root open, four rejections
        (True, "skeptic", "UNGRADED"),
        (True, "malformed", "UNGRADED"),
        (False, "math", "UNGRADED"),  # helper alone cannot certify the target
        (False, "", "BRONZE"),
        (True, "math", "SILVER"),
        (True, "", "GOLD"),
    ],
)
async def test_heavy_evidence_selects_and_persists_safe_grade(
    root_ok: bool, failed_lens: str, expected: str
) -> None:
    def audit(prompt: str, **_: Any) -> str:
        if "FROZEN TARGET:" in prompt:
            return _audit_verdict(True, ["phase A condition"])
        if failed_lens == "malformed" and (
            "AUDIT LENS: skeptic" in prompt or "AUDIT LENS:" not in prompt
        ):
            return "No usable audit"
        lens = prompt.split("AUDIT LENS: ")[1].splitlines()[0]
        return _audit_verdict(failed_lens not in ("all", lens), ["final condition"])

    workspace = FakeEnvDriver(
        files={
            "MerLean/Helper.lean": "lemma helper (n : Nat) : n + 0 = n := rfl\n",
            "MerLean/Main.lean": "theorem main_thm (n : Nat) : n + 0 = n := "
            + ("rfl" if root_ok else "by sorry")
            + "\n",
        },
        run=make_seele_handler(
            build_responses=[
                {
                    "status": "ok",
                    "modules": [{"name": "MerLean.Helper", "state": "built"}],
                    "files": [{"file": "MerLean/Helper.lean", "status": "ok"}],
                },
                {
                    "status": "ok" if root_ok else "failed",
                    "modules": [
                        {
                            "name": "MerLean.Main",
                            "state": "built" if root_ok else "failed",
                        }
                    ],
                    "files": [
                        {
                            "file": "MerLean/Main.lean",
                            "status": "ok" if root_ok else "failed",
                            "clean": root_ok,
                        }
                    ],
                },
            ]
        ),
    )
    result = await run_fake(
        loaded("heavy"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply=_formalization_spec()),
            "prover": FakeAgentDriver(reply=_compile_fix_reply()),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=audit),
        },
        local=workspace,
        params={"angles": "induction", "max_compile_attempts": 1},
    )

    assert result["cone_proved"] is root_ok
    assert result["grade"] == expected
    record = GradeRecord.model_validate_json(
        workspace.text(".merlean/grade_record.json")
    )
    assert record.grade == expected and GradeEngine.verify_record_integrity(record)
    assert record.conditions == ["n : Nat", "phase A condition", "final condition"]
    assert any(e.kind == "seele_build" and e.passed for e in record.evidence)
    assert [e.passed for e in record.evidence if e.kind == "skeptic_audit"] == [
        failed_lens not in ("all", "skeptic", "malformed")
    ]
    if failed_lens == "malformed":
        assert any("no valid verdict" in e.summary for e in record.evidence)
    nodes = json.loads(workspace.text(".merlean/plan_store.json"))["nodes"]
    assert nodes["L1"]["status"] == "PROVED"
    assert (nodes["T_main"]["status"] == "PROVED") is root_ok


async def test_prove_missing_one_requested_file_cannot_claim_gold() -> None:
    result = await run_fake(
        loaded("prove"),
        "Prove both targets",
        agents={
            "prover": FakeAgentDriver(reply=_compile_fix_reply()),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply=_audit_verdict(True)),
        },
        local=FakeEnvDriver(
            files={"MerLean/Target.lean": "theorem t : True := trivial\n"},
            run=make_seele_handler(),
        ),
        params={"target_files": "MerLean/Target.lean,MerLean/Missing.lean"},
    )
    assert result["grade"] == "UNGRADED"
    assert result["all_proved"] is False


async def test_lite_resume_requires_skeptic_verdict_for_same_proof() -> None:
    from types import SimpleNamespace
    from unittest.mock import AsyncMock

    from _workflows.lite import run_lite
    from _workflows.schemas import AuditVerdict

    state: dict[str, Any] = {"pitches": [json.loads(_route_pitch())]}
    workspace = FakeEnvDriver()
    auditor = AsyncMock()
    auditor.run.return_value = AuditVerdict(
        passed=True, summary="checked", conditions_detected=["A"]
    )

    async def run() -> dict[str, Any]:
        return await run_lite(
            "task",
            planner=AsyncMock(run=AsyncMock(return_value="first proof")),
            explorer=AsyncMock(),
            auditor=auditor,
            prover=None,
            workspace=workspace,
            seele=None,
            ctx=SimpleNamespace(state=state),
            max_debate_rounds=1,
        )

    assert (await run())["grade"] == "BRONZE"
    resumed = await run()
    assert resumed["grade"] == "BRONZE"
    assert resumed["conditions"] == ["A"]
    auditor.run.assert_awaited_once()
    state["nl_proof"] = "different proof"
    assert (await run())["grade"] == "UNGRADED"
    state.pop("skeptic_audit")
    state["skeptic_passed"] = True
    assert (await run())["grade"] == "UNGRADED"


async def test_lite_invalid_audit_is_persisted_as_failed_evidence() -> None:
    workspace = FakeEnvDriver()
    result = await run_fake(
        loaded("lite"),
        "Prove n + 0 = n",
        agents={
            "planner": FakeAgentDriver(reply="Complete NL proof."),
            "explorer": FakeAgentDriver(reply=_route_pitch()),
            "auditor": FakeAgentDriver(reply="No usable audit"),
        },
        local=workspace,
        params={"angles": "induction", "max_debate_rounds": 1},
    )
    assert result["grade"] == "UNGRADED"
    assert result["skeptic_passed"] is False
    record = GradeRecord.model_validate_json(
        workspace.text(".merlean/grade_record.json")
    )
    assert not record.evidence[0].passed
    assert "no valid verdict" in record.evidence[0].summary
