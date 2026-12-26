"""MerLean Lite workflow: NL-first exploration, route scouting, skeptic debate, and targeted Seele certificates up to SILVER."""

from __future__ import annotations

import asyncio
import hashlib
import json
from typing import Any

from hmz.flows import (
    Agent,
    FilesEnvMixin,
    FlowContext,
    OutputSchemaError,
    ShellEnvMixin,
)

from _core.plan_store import PlanStore
from _core.research_grade import GradeEngine, GradeLevel, GradeRecord
from _seele.runtime import NativeVerificationError, SeeleBuildResult, SeeleClient
from _workflows.prover_tools import bind_prover_build_context, verify_lite_certificate
from _workflows.schemas import (
    AuditVerdict,
    CompileFixReport,
    RoutePitch,
    run_structured,
)

DEFAULT_LITE_ANGLES: tuple[str, ...] = (
    "algebraic-identity",
    "extremal-invariant",
    "known-theorem-specialization",
)

PLAN_STORE_PATH = ".merlean/plan_store.json"
GRADE_RECORD_PATH = ".merlean/grade_record.json"
NL_PROOF_PATH = ".merlean/lite_proof.md"


def _audit_subject(task: str, proof: str) -> str:
    return hashlib.sha256(json.dumps([task, proof]).encode()).hexdigest()


async def _cold_audit(
    auditor: Agent,
    prompt: str,
    *,
    env: Any,
) -> AuditVerdict:
    session = await auditor.spawn()
    try:
        return await run_structured(
            auditor,
            prompt,
            session=session,
            env=env,
            output_schema=AuditVerdict,
        )
    except OutputSchemaError:
        return AuditVerdict(
            lens="skeptic",
            passed=False,
            summary="skeptic audit returned no valid verdict after retry",
        )


async def run_lite(
    task: str,
    *,
    planner: Agent,
    explorer: Agent,
    auditor: Agent,
    prover: Agent | None,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient | None,
    ctx: FlowContext,
    angles: tuple[str, ...] = DEFAULT_LITE_ANGLES,
    max_debate_rounds: int = 3,
    certificate_file: str = "MerLean/Certificate.lean",
    enable_seele_certificate: bool = True,
) -> dict[str, Any]:
    """Run MerLean Lite: NL-first proof + skeptic debate + optional Seele certificate (max SILVER).

    Structurally cannot record GOLD: only BRONZE (skeptic-cleared NL proof) or SILVER
    (skeptic-cleared NL proof + clean targeted Seele Lean certificate) may be recorded.
    """
    state = ctx.state
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-lite"
    )
    grade_engine = GradeEngine(strict_axioms=True)

    # Step 1: Parallel route scouting (resumable)
    if state is not None and "pitches" in state:
        pitches = [RoutePitch.model_validate(p) for p in state["pitches"]]
    else:

        async def _scout(angle: str) -> RoutePitch:
            session = await explorer.spawn()
            prompt = (
                f"TASK:\n{task}\n\n"
                f"ANGLE: {angle}\n"
                "Pitch ONE concrete mathematical representation and skeleton."
            )
            return await run_structured(
                explorer,
                prompt,
                session=session,
                env=workspace,
                output_schema=RoutePitch,
            )

        pitches = list(await asyncio.gather(*(_scout(a) for a in angles)))
        for pitch in pitches:
            plan_store.add_note(
                topic=f"route:{pitch.route}",
                content=pitch.representation,
                kind="dead_end" if pitch.viability == "dead-angle" else "belief",
                evidence=f"angle={pitch.angle}; viability={pitch.viability}",
            )
        await plan_store.save_to_env(workspace, PLAN_STORE_PATH)
        if state is not None:
            state["pitches"] = [p.model_dump() for p in pitches]

    viable_pitches = [p for p in pitches if p.viability != "dead-angle"]
    chosen = viable_pitches[0] if viable_pitches else pitches[0]

    # Step 2 & 3: NL proof drafting + adversarial skeptic debate loop
    start_round = (
        int(state["debate_round"])
        if state is not None and "debate_round" in state
        else 0
    )
    nl_proof = (
        str(state["nl_proof"]) if state is not None and "nl_proof" in state else ""
    )
    skeptic_passed = False
    prior_objections: list[str] = (
        list(state["prior_objections"])
        if state is not None and "prior_objections" in state
        else []
    )
    conditions: list[str] = (
        list(state["conditions"]) if state is not None and "conditions" in state else []
    )

    # A legacy status flag alone is not an audit. Reuse the actual verdict
    # only for the task and proof it covered, otherwise continue the debate.
    if (
        nl_proof
        and state is not None
        and "skeptic_audit" in state
        and state["skeptic_audit"]["subject"] == _audit_subject(task, nl_proof)
    ):
        verdict = AuditVerdict.model_validate(
            state["skeptic_audit"]["verdict"], strict=True
        )
        skeptic_passed = verdict.passed
        conditions = list(dict.fromkeys([*conditions, *verdict.conditions_detected]))
        grade_engine.record_audit_evidence(
            kind="skeptic_audit",
            passed=verdict.passed,
            summary=verdict.summary or f"skeptic round {start_round}",
            payload=verdict.model_dump(),
        )

    for round_idx in range(start_round, max(1, max_debate_rounds)):
        if skeptic_passed:
            break
        planner_session = await planner.spawn()
        draft_prompt = (
            f"TASK:\n{task}\n\n"
            f"CHOSEN ROUTE: {chosen.route} ({chosen.angle})\n"
            f"REPRESENTATION: {chosen.representation}\n"
            f"SKELETON: {chosen.skeleton}\n"
        )
        if prior_objections:
            draft_prompt += "\nPRIOR SKEPTIC OBJECTIONS TO REPAIR:\n" + "\n".join(
                f"- {obj}" for obj in prior_objections
            )
        nl_proof = await planner.run(
            draft_prompt, session=planner_session, env=workspace
        )
        await workspace.write(NL_PROOF_PATH, nl_proof.encode("utf-8"))

        skeptic_prompt = (
            f"DOSSIER / TASK:\n{task}\n\n"
            f"NL PROOF DRAFT (round {round_idx + 1}):\n{nl_proof}\n\n"
            f"PRIOR OBJECTIONS: {prior_objections}\n"
            "Attack every step for validity, interface lies, circularity, and hidden hypotheses."
        )
        verdict = await _cold_audit(auditor, skeptic_prompt, env=workspace)
        grade_engine.record_audit_evidence(
            kind="skeptic_audit",
            passed=verdict.passed,
            summary=verdict.summary or f"skeptic round {round_idx + 1}",
            payload=verdict.model_dump(),
        )
        conditions = list(dict.fromkeys([*conditions, *verdict.conditions_detected]))
        skeptic_passed = verdict.passed
        prior_objections = list(verdict.objections)

        if state is not None:
            state["debate_round"] = round_idx + 1
            state["nl_proof"] = nl_proof
            state["skeptic_audit"] = {
                "subject": _audit_subject(task, nl_proof),
                "verdict": verdict.model_dump(),
            }
            state["prior_objections"] = prior_objections
            state["conditions"] = conditions

    # Step 4: Optional targeted Seele Lean certificate (upgrades BRONZE -> SILVER, never GOLD)
    certificate_passed = False
    native_failure = None
    seele_summary: str | None = None
    if (
        skeptic_passed
        and enable_seele_certificate
        and prover is not None
        and seele is not None
    ):
        search_res = await seele.search(chosen.route, top_k=5)
        prover_session = await prover.spawn()
        guard_notice = seele.anti_copy_prompt_notice()
        cert_prompt = (
            f"Write a targeted Lean 4 certificate in `{certificate_file}` for:\n{task}\n\n"
            f"SEELE_ENV: {seele.shell_env_assignment()}\n"
            f"BUILD_TOOL: lean_build check --file {certificate_file}\n"
            f"{guard_notice}"
            f"NL PROOF:\n{nl_proof}\n\n"
            f"SEELE SEARCH HITS: {[h.model_dump() for h in search_res.hits]}\n"
            "Verify your certificate interactively with `lean_build check --file "
            f"{certificate_file}` (enforces Stock Lean v4.36.0 scheme_c_v3 + nanoda), "
            "ensuring zero sorry and standard Lean 4 axioms only."
        )

        async def _lite_interactive_check(
            req_path: str, force: bool
        ) -> tuple[SeeleBuildResult, bool]:
            res = await verify_lite_certificate(
                req_path,
                workspace=workspace,
                seele=seele,
                force=force,
            )
            return res, True

        with bind_prover_build_context(
            target_file=certificate_file,
            seele=seele,
            check_fn=_lite_interactive_check,
        ):
            await run_structured(
                prover,
                cert_prompt,
                session=prover_session,
                env=workspace,
                output_schema=CompileFixReport,
            )
        build_res = await verify_lite_certificate(
            certificate_file,
            workspace=workspace,
            seele=seele,
        )
        ev = grade_engine.verify_seele_evidence(
            build_res, summary=f"targeted Lite certificate: {certificate_file}"
        )
        certificate_passed = ev.passed and bool(build_res.native_inputs)
        if (
            build_res.native_failed
            or build_res.error_kind == "stale"
            or (ev.passed and not certificate_passed)
        ):
            native_failure = build_res.error or "missing native Stock Lean receipt"
        seele_summary = ev.summary

    # Step 5: Record grade (structurally capped at SILVER by GradeEngine)
    achieved_grade: GradeLevel
    if skeptic_passed and certificate_passed:
        achieved_grade = "SILVER"
    elif skeptic_passed:
        achieved_grade = "BRONZE"
    else:
        achieved_grade = "UNGRADED"

    record: GradeRecord = grade_engine.record_grade(
        target_id=chosen.route,
        grade=achieved_grade,
        workflow="lite",
        conditions=conditions,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    if native_failure:
        raise NativeVerificationError(native_failure)

    return {
        "workflow": "lite",
        "grade": record.grade,
        "route": chosen.route,
        "skeptic_passed": skeptic_passed,
        "certificate_passed": certificate_passed,
        "seele_summary": seele_summary,
        "conditions": record.conditions,
        "record_hash": record.record_hash,
    }
