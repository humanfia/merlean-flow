"""Root checks are bound to requested targets even across resume and final audit."""

import json
from types import SimpleNamespace
from unittest.mock import AsyncMock

import pytest
from hmz.flows import ExecResult
from hmz.sdk.faking import FakeEnvDriver

from _core.plan_store import PlanStore
from _core.research_grade import AnchorMismatchError, GradeEngine, GradeRecord
from _seele.runtime import NativeVerificationError, SeeleClient
from _workflows import heavy
from _workflows.schemas import AuditVerdict
from tests.kit import make_seele_handler
from tests.test_workflows import _formalization_spec


async def test_default_node_class_cannot_bypass_nanoda_on_resume():
    handler = make_seele_handler()
    checks = []

    def run(cmd, env):
        result = handler(cmd, env)
        argv = list(getattr(cmd, "argv", cmd))
        if "seele-stock-check" not in argv:
            return result
        checks.append("SEELE_CHECK_NANODA=1" in argv and argv[-1] == "1")
        payload = json.loads(result.stdout)
        payload["scheme_c_results"]["User"]["nanoda_verified"] = len(checks) == 1
        return ExecResult(0, json.dumps(payload), "")

    ws = FakeEnvDriver(files={"User.lean": "def value := 2\n"}, run=run)
    plan = PlanStore()
    plan.add_node(
        "goal",
        title="goal",
        statement="def value",
        lean_file="User.lean",
        node_class="NOVEL",
    )
    client = SeeleClient(ws, endpoint="offline", stock_compat="off")
    for expected in (True, False):
        assert (
            await heavy._drive_ready_dag(
                "goal",
                prover=None,
                explorer=None,
                workspace=ws,
                seele=client,
                plan_store=plan,
                grade_engine=GradeEngine(),
            )
            is expected
        )
        plan = await PlanStore.load_from_env(ws, heavy.PLAN_STORE_PATH)
    assert checks == [True, True]
    assert not plan.get_node("goal").native_inputs
    assert plan.get_node("goal").status == "FAILED"


async def test_template_cannot_supply_native_proof_evidence():
    ws = FakeEnvDriver(
        files={"Challenge.lean": "import Init\n"}, run=make_seele_handler()
    )
    result = await SeeleClient(ws, endpoint="offline").build(
        "Challenge.lean", stock=True
    )
    assert not result.is_clean_kernel_proof
    assert result.native_failed and not result.native_inputs


async def test_requested_file_outside_plan_changed_during_audit(monkeypatch):
    ws = FakeEnvDriver(
        files={
            "MerLean/Main.lean": "theorem main_thm (n : Nat) : n + 0 = n := rfl",
            "MerLean/Helper.lean": "lemma helper (n : Nat) : n + 0 = n := rfl",
            "Extra.lean": "theorem extra : True := trivial",
        },
        run=make_seele_handler(),
    )

    async def edit_after_verification(*args, **kwargs):
        await ws.write("Extra.lean", b"theorem extra : True := by sorry")
        kwargs["grade_engine"].record_audit_evidence(
            kind="skeptic_audit", passed=True, summary="ok"
        )
        return True, []

    monkeypatch.setattr(heavy, "_run_gold_audits", edit_after_verification)
    state = {
        "formalization": json.loads(_formalization_spec()),
        "faithfulness_audit": AuditVerdict(passed=True, summary="checked").model_dump(),
        "routes": [],
    }
    with pytest.raises(NativeVerificationError, match="stale"):
        await heavy.run_auto_research(
            "Check targets",
            planner=None,
            prover=None,
            explorer=None,
            auditor=None,
            workspace=ws,
            seele=SeeleClient(ws, endpoint="offline"),
            ctx=SimpleNamespace(state=state),
            target_files=("MerLean/Main.lean", "Extra.lean"),
        )
    saved = await PlanStore.load_from_env(ws, heavy.PLAN_STORE_PATH)
    assert not saved.is_cone_proved("T_main")
    assert GradeRecord.model_validate_json(
        ws.text(heavy.GRADE_RECORD_PATH)
    ).grade not in {"GOLD", "SILVER"}


@pytest.mark.parametrize("changed", [b"theorem t : 1 = 1 := rfl", b"import Init\n"])
async def test_prove_resume_rejects_changed_or_missing_declarations(changed):
    ws = FakeEnvDriver(
        files={"User.lean": "theorem t : True := trivial"}, run=make_seele_handler()
    )
    auditor = AsyncMock()
    auditor.run.return_value = AuditVerdict(passed=True, summary="checked")
    ctx = SimpleNamespace(state={})

    async def run():
        return await heavy.run_prove(
            "Test",
            prover=None,
            explorer=None,
            auditor=auditor,
            workspace=ws,
            seele=SeeleClient(ws, endpoint="offline"),
            ctx=ctx,
            target_files=("User.lean",),
        )

    assert (await run())["grade"] == "GOLD"
    await ws.write("User.lean", changed)
    with pytest.raises(AnchorMismatchError):
        await run()
    saved = await PlanStore.load_from_env(ws, heavy.PLAN_STORE_PATH)
    assert not saved.get_node("prove:t").proof_hash
