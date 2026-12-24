"""Isolated paper-writing workflow: compose, -vN refine, and read-only audit preserving recorded grades."""

from __future__ import annotations

from typing import Any, Literal

from hmz.flows import Agent, EnvFileNotFound, FilesEnvMixin, FlowContext, Permission

from _core.plan_store import PlanStore
from _core.research_grade import GradeEngine, GradeRecord
from _workflows.schemas import PaperAuditReport, PaperDraft, run_structured

PLAN_STORE_PATH = ".merlean/plan_store.json"
GRADE_RECORD_PATH = ".merlean/grade_record.json"

PaperMode = Literal["compose", "refine", "audit"]


def _paper_path(base_dir: str, version: int, ext: str) -> str:
    clean_dir = base_dir.rstrip("/")
    clean_ext = ext.lstrip(".")
    return f"{clean_dir}/paper-v{version}.{clean_ext}"


async def run_paper_writing(
    task: str,
    *,
    writer: Agent,
    workspace: FilesEnvMixin,
    ctx: FlowContext,
    mode: PaperMode = "compose",
    output_dir: str = "paper",
    version: int = 1,
    file_ext: str = "tex",
) -> dict[str, Any]:
    """Run isolated paper composition, -vN refinement, or read-only audit.

    Preserves the recorded research grade and all declared conditions from
    ``.merlean/grade_record.json``. In ``audit`` mode, derives a strictly
    read-only writer session.
    """
    state = ctx.state
    record: GradeRecord | None = await GradeEngine.load_record_from_env(
        workspace, GRADE_RECORD_PATH
    )
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-paper"
    )

    recorded_grade = record.grade if record is not None else "UNGRADED"
    recorded_conditions = record.conditions if record is not None else []
    target_path = _paper_path(output_dir, version, file_ext)

    if mode == "audit":
        ro_writer = writer.derive(permission=Permission(preset="read-only"))
        try:
            manuscript = (await workspace.read(target_path)).decode("utf-8")
        except EnvFileNotFound:
            manuscript = ""

        session = await ro_writer.spawn()
        report = await run_structured(
            ro_writer,
            f"READ-ONLY PAPER AUDIT\n\n"
            f"INSTRUCTIONS:\n{task}\n\n"
            f"RECORDED GRADE: {recorded_grade}\n"
            f"RECORDED CONDITIONS: {recorded_conditions}\n"
            f"MANUSCRIPT ({target_path}):\n{manuscript}\n\n"
            "Verify that the manuscript does not inflate the recorded grade or omit any declared condition.",
            session=session,
            env=workspace,
            output_schema=PaperAuditReport,
        )
        if record is not None:
            GradeEngine.verify_grade_preservation(
                record,
                claimed_grade=report.claimed_grade,
                claimed_conditions=report.claimed_conditions,
            )
        return {
            "workflow": "paper_writing",
            "mode": "audit",
            "path": target_path,
            "passed": report.passed,
            "recorded_grade": recorded_grade,
            "claimed_grade": report.claimed_grade,
            "claimed_conditions": report.claimed_conditions,
            "issues": report.issues,
            "summary": report.summary,
        }

    # Compose or Refine (-vN)
    prior_content = ""
    effective_version = version
    if mode == "refine":
        prev_version = max(1, version - 1)
        prev_path = _paper_path(output_dir, prev_version, file_ext)
        try:
            prior_content = (await workspace.read(prev_path)).decode("utf-8")
        except EnvFileNotFound:
            prior_content = ""
        if effective_version <= 1:
            effective_version = 2
        target_path = _paper_path(output_dir, effective_version, file_ext)

    if state is not None and state.get("last_written_path") == target_path:
        return {
            "workflow": "paper_writing",
            "mode": mode,
            "path": target_path,
            "version": effective_version,
            "recorded_grade": recorded_grade,
            "resumed": True,
        }

    session = await writer.spawn()
    prompt = (
        f"ISOLATED PAPER {mode.upper()} (v{effective_version})\n\n"
        f"INSTRUCTIONS:\n{task}\n\n"
        f"RECORDED GRADE (DO NOT INFLATE): {recorded_grade}\n"
        f"DECLARED CONDITIONS (MUST PRESERVE ALL): {recorded_conditions}\n"
        f"PROVED NODES: {[n.id for n in plan_store.nodes.values() if n.status == 'PROVED']}\n"
    )
    if prior_content:
        prompt += f"\nPRIOR MANUSCRIPT DRAFT:\n{prior_content}\n"

    draft = await run_structured(
        writer,
        prompt,
        session=session,
        env=workspace,
        output_schema=PaperDraft,
    )

    if record is not None:
        GradeEngine.verify_grade_preservation(
            record,
            claimed_grade=draft.claimed_grade,
            claimed_conditions=draft.claimed_conditions,
        )

    await workspace.write(target_path, draft.content.encode("utf-8"))
    if state is not None:
        state["last_written_path"] = target_path
        state["last_version"] = effective_version

    return {
        "workflow": "paper_writing",
        "mode": mode,
        "path": target_path,
        "version": effective_version,
        "title": draft.title,
        "recorded_grade": recorded_grade,
        "claimed_grade": draft.claimed_grade,
        "claimed_conditions": draft.claimed_conditions,
    }
