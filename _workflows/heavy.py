"""MerLean Heavy unified engine: auto_research, formalize, prove, and translate."""

from __future__ import annotations

import asyncio
import hashlib
import re
from typing import Any

from hmz.flows import Agent, EnvFileNotFound, FilesEnvMixin, FlowContext, ShellEnvMixin

from _core.plan_store import PlanNode, PlanStore
from _core.research_grade import GradeEngine, GradeRecord, WorkflowKind
from _seele.runtime import SeeleClient
from _workflows.schemas import (
    AuditVerdict,
    CompileFixReport,
    ExploreReport,
    FormalizationSpec,
    RoutePitch,
)

PLAN_STORE_PATH = ".merlean/plan_store.json"
GRADE_RECORD_PATH = ".merlean/grade_record.json"

DEFAULT_HEAVY_ANGLES: tuple[str, ...] = (
    "algebraic-identity",
    "induction-recursion",
    "extremal-exchange",
)

_DECL_RE = re.compile(
    r"(?m)^(?:theorem|lemma|def)\s+([A-Za-z0-9_.']+)([^\n]*?):=\s*by\b"
)
_SORRY_TOKEN_RE = re.compile(r"\b(?:sorry|admit)\b")


async def _cold_audit(
    auditor: Agent,
    *,
    lens: str,
    prompt: str,
    env: Any,
) -> AuditVerdict:
    session = await auditor.spawn()
    verdict = await auditor.run(
        f"AUDIT LENS: {lens}\n\n{prompt}",
        session=session,
        env=env,
        output_schema=AuditVerdict,
    )
    return verdict.model_copy(update={"lens": lens})


async def _prove_node_with_fence(
    node: PlanNode,
    *,
    prover: Agent,
    explorer: Agent | None,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient,
    plan_store: PlanStore,
    grade_engine: GradeEngine,
    file_locks: dict[str, asyncio.Lock],
    max_attempts: int = 3,
    target_decl: str | None = None,
) -> bool:
    """Compile-fix a single READY node with per-file write fencing and Seele verification."""
    lock = file_locks.setdefault(node.lean_file, asyncio.Lock())
    async with lock:
        plan_store.mark_in_progress(node.id)
        search_res = await seele.search(f"{node.lean_decl} {node.statement}", top_k=8)
        plan_hits = plan_store.search(node.statement, limit=5)

        last_diagnostics: list[str] = []
        for attempt in range(1, max(1, max_attempts) + 1):
            session = await prover.spawn()
            prompt = (
                f"FILE: {node.lean_file}\n"
                f"STATEMENT_ID: {node.id}\n"
                f"DECL: {node.lean_decl}\n"
                f"STATEMENT: {node.statement}\n"
                f"DEPS: {node.deps}\n"
                f"AXIOM_POLICY: strict (0 sorry, standard axioms only)\n"
                f"PLAN_GRAPH_CONTEXT: {plan_hits}\n"
                f"SEELE_SEARCH_HITS: {[h.model_dump() for h in search_res.hits]}\n"
            )
            if last_diagnostics:
                prompt += "\nPREVIOUS SEELE DIAGNOSTICS:\n" + "\n".join(
                    f"- {d}" for d in last_diagnostics
                )

            report = await prover.run(
                prompt,
                session=session,
                env=workspace,
                output_schema=CompileFixReport,
            )

            # Enforce theorem-face anchor lock if this node is a frozen target.
            if (
                target_decl
                and node.lean_decl == target_decl
                and report.signature.strip()
            ):
                grade_engine.verify_anchor(target_decl, report.signature)

            build_res = await seele.build(node.lean_file)
            ev = grade_engine.verify_seele_evidence(
                build_res,
                summary=f"node={node.id} attempt={attempt} file={node.lean_file}",
            )
            if ev.passed:
                proof_hash = hashlib.sha256(
                    f"{node.id}:{ev.digest}".encode()
                ).hexdigest()
                plan_store.mark_proved(node.id, proof_hash=proof_hash)
                return True

            last_diagnostics = [
                f"{m.severity} {m.file}:{m.line}:{m.column}: {m.text}"
                for m in build_res.all_messages
            ] or ([build_res.error] if build_res.error else ["seele build failed"])

            # Consult read-only explorer scout when stuck before final retry.
            if explorer is not None and attempt == max_attempts - 1:
                exp_session = await explorer.spawn()
                exp_report = await explorer.run(
                    f"TOPIC: unblock Lean 4 proof for {node.lean_decl}\n"
                    f"STATEMENT: {node.statement}\n"
                    f"DIAGNOSTICS: {last_diagnostics}",
                    session=exp_session,
                    env=workspace,
                    output_schema=ExploreReport,
                )
                plan_store.add_note(
                    topic=f"explore:{node.id}",
                    content=exp_report.answer,
                    kind="belief",
                    evidence="; ".join(exp_report.evidence),
                    node_ids=[node.id],
                )

        plan_store.mark_failed(
            node.id,
            reason=f"failed after {max_attempts} compile-fix attempts",
            diagnostics=last_diagnostics,
        )
        return False


async def _drive_ready_dag(
    target_id: str,
    *,
    prover: Agent,
    explorer: Agent | None,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient,
    plan_store: PlanStore,
    grade_engine: GradeEngine,
    max_parallel_nodes: int = 3,
    max_compile_attempts: int = 3,
    max_rounds: int = 12,
    route_id: str | None = None,
    target_decl: str | None = None,
) -> bool:
    """Dispatch READY plan nodes in parallel with per-file write fencing until cone closure."""
    file_locks: dict[str, asyncio.Lock] = {}
    sem = asyncio.Semaphore(max(1, max_parallel_nodes))

    async def _bounded_prove(node: PlanNode) -> bool:
        async with sem:
            return await _prove_node_with_fence(
                node,
                prover=prover,
                explorer=explorer,
                workspace=workspace,
                seele=seele,
                plan_store=plan_store,
                grade_engine=grade_engine,
                file_locks=file_locks,
                max_attempts=max_compile_attempts,
                target_decl=target_decl,
            )

    for _ in range(max(1, max_rounds)):
        if plan_store.is_cone_proved(target_id):
            return True
        ready = plan_store.ready_nodes(route_id=route_id)
        if not ready:
            break
        results = await asyncio.gather(*(_bounded_prove(n) for n in ready))
        await plan_store.save_to_env(workspace, PLAN_STORE_PATH)
        if not any(results):
            break

    return plan_store.is_cone_proved(target_id)


async def _run_gold_audits(
    auditor: Agent,
    *,
    task: str,
    target_id: str,
    workspace: Any,
    grade_engine: GradeEngine,
    include_decomposition: bool = True,
) -> tuple[bool, list[str]]:
    """Run independent cold-start read-only auditor gates required for GOLD."""
    lenses: list[tuple[str, Any]] = [
        ("faithfulness", "faithfulness_audit"),
        ("math", "math_audit"),
        ("skeptic", "skeptic_audit"),
    ]
    if include_decomposition:
        lenses.append(("decomposition", "decomposition_audit"))

    verdicts = await asyncio.gather(
        *(
            _cold_audit(
                auditor,
                lens=lens,
                prompt=(
                    f"TARGET: {target_id}\n"
                    f"TASK:\n{task}\n"
                    f"Perform an independent read-only {lens} audit."
                ),
                env=workspace,
            )
            for lens, _ in lenses
        )
    )
    all_passed = True
    conditions: list[str] = []
    for (_lens, ev_kind), verdict in zip(lenses, verdicts, strict=True):
        grade_engine.record_audit_evidence(
            kind=ev_kind,
            passed=verdict.passed,
            summary=verdict.summary or f"{_lens} audit",
            payload=verdict.model_dump(),
        )
        if not verdict.passed:
            all_passed = False
        conditions.extend(verdict.conditions_detected)
    return all_passed, list(dict.fromkeys(conditions))


async def run_auto_research(
    task: str,
    *,
    planner: Agent,
    prover: Agent,
    explorer: Agent,
    auditor: Agent,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient,
    ctx: FlowContext,
    angles: tuple[str, ...] = DEFAULT_HEAVY_ANGLES,
    max_parallel_routes: int = 2,
    max_parallel_nodes: int = 3,
    max_compile_attempts: int = 3,
) -> dict[str, Any]:
    """MerLean Heavy auto-research: Phase A target freeze + Phase B multi-route portfolio racing to GOLD."""
    state = ctx.state
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-heavy"
    )
    grade_engine = GradeEngine(strict_axioms=True)

    # Phase A: Faithful formalization & target freeze (resumable)
    if state is not None and "formalization" in state:
        spec = FormalizationSpec.model_validate(state["formalization"])
    else:
        planner_session = await planner.spawn()
        spec = await planner.run(
            f"PHASE A — FAITHFUL FORMALIZATION\n\nTASK:\n{task}\n\n"
            "Produce the exact Lean 4 target signature, any public conditions, "
            "and the initial proof-plan DAG nodes.",
            session=planner_session,
            env=workspace,
            output_schema=FormalizationSpec,
        )
        if state is not None:
            state["formalization"] = spec.model_dump()

    grade_engine.freeze_anchor(
        decl_name=spec.target_decl,
        lean_file=spec.target_file,
        signature=spec.target_signature,
        conditions=spec.conditions,
    )

    if spec.target_id not in plan_store.nodes:
        if spec.nodes:
            for node_spec in spec.nodes:
                plan_store.add_node(
                    node_spec.id,
                    title=node_spec.title,
                    statement=node_spec.statement,
                    lean_file=node_spec.lean_file,
                    lean_decl=node_spec.lean_decl,
                    node_class=node_spec.node_class,
                    deps=node_spec.deps,
                )
        if spec.target_id not in plan_store.nodes:
            plan_store.add_node(
                spec.target_id,
                title=spec.target_decl,
                statement=spec.target_signature,
                lean_file=spec.target_file,
                lean_decl=spec.target_decl,
                node_class="TARGET",
                deps=[n.id for n in spec.nodes if n.id != spec.target_id],
            )
        await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    # Phase A cold-start faithfulness check
    faith_verdict = await _cold_audit(
        auditor,
        lens="faithfulness",
        prompt=(
            f"TASK:\n{task}\n\n"
            f"FROZEN TARGET: {spec.target_decl} in {spec.target_file}\n"
            f"SIGNATURE: {spec.target_signature}\n"
            f"CONDITIONS: {spec.conditions}"
        ),
        env=workspace,
    )
    grade_engine.record_audit_evidence(
        kind="faithfulness_audit",
        passed=faith_verdict.passed,
        summary=faith_verdict.summary or "Phase A faithfulness check",
        payload=faith_verdict.model_dump(),
    )

    # Phase B: Multi-route portfolio scouting bounded by Semaphore
    route_sem = asyncio.Semaphore(max(1, max_parallel_routes))

    async def _scout_route(angle: str) -> RoutePitch:
        async with route_sem:
            session = await explorer.spawn()
            return await explorer.run(
                f"TASK:\n{task}\nANGLE: {angle}\n"
                f"FROZEN TARGET: {spec.target_signature}",
                session=session,
                env=workspace,
                output_schema=RoutePitch,
            )

    if state is not None and "routes" in state:
        routes = [RoutePitch.model_validate(r) for r in state["routes"]]
    else:
        routes = list(await asyncio.gather(*(_scout_route(a) for a in angles)))
        for route in routes:
            plan_store.add_note(
                topic=f"route:{route.route}",
                content=route.representation,
                kind="dead_end" if route.viability == "dead-angle" else "belief",
                evidence=f"angle={route.angle}; viability={route.viability}",
            )
        if state is not None:
            state["routes"] = [r.model_dump() for r in routes]

    # Execute READY-node parallel compile-fix DAG until target cone closes
    cone_proved = await _drive_ready_dag(
        spec.target_id,
        prover=prover,
        explorer=explorer,
        workspace=workspace,
        seele=seele,
        plan_store=plan_store,
        grade_engine=grade_engine,
        max_parallel_nodes=max_parallel_nodes,
        max_compile_attempts=max_compile_attempts,
        target_decl=spec.target_decl,
    )

    # Cold-start GOLD semantic audits
    audits_passed, audit_conditions = await _run_gold_audits(
        auditor,
        task=task,
        target_id=spec.target_id,
        workspace=workspace,
        grade_engine=grade_engine,
        include_decomposition=True,
    )

    merged_conditions = list(dict.fromkeys([*spec.conditions, *audit_conditions]))
    final_grade = (
        "GOLD" if (cone_proved and audits_passed and faith_verdict.passed) else "SILVER"
    )
    if final_grade == "SILVER" and not any(
        e.kind == "seele_build" and e.passed for e in grade_engine.evidence
    ):
        final_grade = "BRONZE" if audits_passed else "UNGRADED"

    record: GradeRecord = grade_engine.record_grade(
        target_id=spec.target_id,
        grade=final_grade,
        workflow="heavy",
        conditions=merged_conditions,
        plan_store=plan_store if final_grade == "GOLD" else None,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    return {
        "workflow": "heavy",
        "grade": record.grade,
        "target_id": spec.target_id,
        "target_decl": spec.target_decl,
        "cone_proved": cone_proved,
        "audits_passed": audits_passed and faith_verdict.passed,
        "routes_scouted": [r.route for r in routes],
        "conditions": record.conditions,
        "record_hash": record.record_hash,
    }


async def run_formalize(
    task: str,
    *,
    planner: Agent,
    prover: Agent,
    explorer: Agent,
    auditor: Agent,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient,
    ctx: FlowContext,
    max_parallel_nodes: int = 3,
    max_compile_attempts: int = 3,
) -> dict[str, Any]:
    """Extract a supplied NL proof/paper into PlanStore and close the full dependency cone to GOLD."""
    state = ctx.state
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-formalize"
    )
    grade_engine = GradeEngine(strict_axioms=True)

    if state is not None and "formalize_spec" in state:
        spec = FormalizationSpec.model_validate(state["formalize_spec"])
    else:
        planner_session = await planner.spawn()
        spec = await planner.run(
            f"EXTRACT SUPPLIED PROOF INTO FORMAL PLAN DAG\n\nSOURCE:\n{task}\n\n"
            "List every lemma/definition node with explicit dependencies and exact Lean 4 target signature.",
            session=planner_session,
            env=workspace,
            output_schema=FormalizationSpec,
        )
        if state is not None:
            state["formalize_spec"] = spec.model_dump()

    grade_engine.freeze_anchor(
        decl_name=spec.target_decl,
        lean_file=spec.target_file,
        signature=spec.target_signature,
        conditions=spec.conditions,
    )

    for node_spec in spec.nodes:
        if node_spec.id not in plan_store.nodes:
            plan_store.add_node(
                node_spec.id,
                title=node_spec.title,
                statement=node_spec.statement,
                lean_file=node_spec.lean_file,
                lean_decl=node_spec.lean_decl,
                node_class=node_spec.node_class,
                deps=node_spec.deps,
            )
    if spec.target_id not in plan_store.nodes:
        plan_store.add_node(
            spec.target_id,
            title=spec.target_decl,
            statement=spec.target_signature,
            lean_file=spec.target_file,
            lean_decl=spec.target_decl,
            node_class="TARGET",
            deps=[n.id for n in spec.nodes if n.id != spec.target_id],
        )
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    cone_proved = await _drive_ready_dag(
        spec.target_id,
        prover=prover,
        explorer=explorer,
        workspace=workspace,
        seele=seele,
        plan_store=plan_store,
        grade_engine=grade_engine,
        max_parallel_nodes=max_parallel_nodes,
        max_compile_attempts=max_compile_attempts,
        target_decl=spec.target_decl,
    )

    audits_passed, audit_conditions = await _run_gold_audits(
        auditor,
        task=task,
        target_id=spec.target_id,
        workspace=workspace,
        grade_engine=grade_engine,
        include_decomposition=True,
    )

    workflow_kind: WorkflowKind = "formalize"
    grade = "GOLD" if (cone_proved and audits_passed) else "UNGRADED"
    record = grade_engine.record_grade(
        target_id=spec.target_id,
        grade=grade,
        workflow=workflow_kind,
        conditions=list(dict.fromkeys([*spec.conditions, *audit_conditions])),
        plan_store=plan_store if grade == "GOLD" else None,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    return {
        "workflow": "formalize",
        "grade": record.grade,
        "target_id": spec.target_id,
        "cone_proved": cone_proved,
        "audits_passed": audits_passed,
        "conditions": record.conditions,
        "record_hash": record.record_hash,
    }


def _extract_anchored_decls(source: str) -> list[tuple[str, str]]:
    decls: list[tuple[str, str]] = []
    for match in _DECL_RE.finditer(source):
        name = match.group(1)
        sig = f"theorem {name}{match.group(2)}".strip()
        decls.append((name, sig))
    return decls


async def run_prove(
    task: str,
    *,
    prover: Agent,
    explorer: Agent,
    auditor: Agent,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient,
    ctx: FlowContext,
    target_files: tuple[str, ...],
    max_compile_attempts: int = 3,
) -> dict[str, Any]:
    """Fill sorry/admit in existing Lean 4 files while preserving anchored signatures."""
    state = ctx.state
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-prove"
    )
    grade_engine = GradeEngine(strict_axioms=True)
    completed: set[str] = set(
        state["proved_files"] if state is not None and "proved_files" in state else []
    )

    anchored_files: list[str] = []
    for file_path in target_files:
        try:
            raw = (await workspace.read(file_path)).decode("utf-8")
        except EnvFileNotFound:
            continue
        decls = _extract_anchored_decls(raw)
        if not decls:
            decls = [
                (file_path.replace("/", ".").removesuffix(".lean"), f"file {file_path}")
            ]
        for decl_name, sig in decls:
            grade_engine.freeze_anchor(
                decl_name=decl_name,
                lean_file=file_path,
                signature=sig,
            )
            node_id = f"prove:{decl_name}"
            if node_id not in plan_store.nodes:
                plan_store.add_node(
                    node_id,
                    title=decl_name,
                    statement=sig,
                    lean_file=file_path,
                    lean_decl=decl_name,
                    node_class="TARGET",
                )
        anchored_files.append(file_path)

    file_locks: dict[str, asyncio.Lock] = {}
    all_proved = True
    for file_path in anchored_files:
        if file_path in completed:
            for node in plan_store.nodes.values():
                if node.lean_file == file_path:
                    plan_store.mark_proved(node.id, proof_hash="resumed")
            continue

        file_nodes = [n for n in plan_store.nodes.values() if n.lean_file == file_path]
        for node in file_nodes:
            ok = await _prove_node_with_fence(
                node,
                prover=prover,
                explorer=explorer,
                workspace=workspace,
                seele=seele,
                plan_store=plan_store,
                grade_engine=grade_engine,
                file_locks=file_locks,
                max_attempts=max_compile_attempts,
                target_decl=node.lean_decl,
            )
            if not ok:
                all_proved = False
        if all_proved:
            completed.add(file_path)
            if state is not None:
                state["proved_files"] = sorted(completed)

    target_id = next(iter(plan_store.nodes)) if plan_store.nodes else "prove:empty"
    audits_passed, audit_conditions = await _run_gold_audits(
        auditor,
        task=task,
        target_id=target_id,
        workspace=workspace,
        grade_engine=grade_engine,
        include_decomposition=False,
    )

    grade = "GOLD" if (all_proved and anchored_files and audits_passed) else "UNGRADED"
    record = grade_engine.record_grade(
        target_id=target_id,
        grade=grade,
        workflow="prove",
        conditions=audit_conditions,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    return {
        "workflow": "prove",
        "grade": record.grade,
        "files": anchored_files,
        "all_proved": all_proved,
        "audits_passed": audits_passed,
        "record_hash": record.record_hash,
    }


async def run_translate(
    task: str,
    *,
    planner: Agent,
    auditor: Agent,
    workspace: ShellEnvMixin & FilesEnvMixin,
    seele: SeeleClient,
    ctx: FlowContext,
    output_file: str = "MerLean/Statement.lean",
) -> dict[str, Any]:
    """Statement-only Lean 4 translation with back-translation & vacuity check (explicitly UNGRADED)."""
    state = ctx.state
    grade_engine = GradeEngine(strict_axioms=True)

    if state is not None and "translated_spec" in state:
        spec = FormalizationSpec.model_validate(state["translated_spec"])
    else:
        session = await planner.spawn()
        spec = await planner.run(
            f"STATEMENT-ONLY TRANSLATION (NO PROOF — USE `sorry` BODY)\n\n"
            f"TARGET FILE: {output_file}\n"
            f"SOURCE STATEMENT:\n{task}",
            session=session,
            env=workspace,
            output_schema=FormalizationSpec,
        )
        if state is not None:
            state["translated_spec"] = spec.model_dump()

    lean_target = spec.target_file or output_file
    grade_engine.freeze_anchor(
        decl_name=spec.target_decl,
        lean_file=lean_target,
        signature=spec.target_signature,
        conditions=spec.conditions,
    )

    # Syntax & type-check via Seele (sorry is explicitly allowed because translate is unproved).
    build_res = await seele.build(lean_target)
    seele_ev = grade_engine.verify_seele_evidence(
        build_res,
        allow_sorry=True,
        summary=f"statement-only typecheck for {lean_target}",
    )

    # Cold-start back-translation & vacuity check by read-only auditor.
    vacuity_verdict = await _cold_audit(
        auditor,
        lens="back-translation-vacuity",
        prompt=(
            f"ORIGINAL STATEMENT:\n{task}\n\n"
            f"TRANSLATED LEAN SIGNATURE:\n{spec.target_signature}\n\n"
            "Verify exact semantic equivalence, quantifier order, and non-vacuity."
        ),
        env=workspace,
    )
    grade_engine.record_audit_evidence(
        kind="faithfulness_audit",
        passed=vacuity_verdict.passed,
        summary=vacuity_verdict.summary or "back-translation & vacuity audit",
        payload=vacuity_verdict.model_dump(),
    )

    # Translate is structurally UNGRADED (explicitly unproved).
    record = grade_engine.record_grade(
        target_id=spec.target_id,
        grade="UNGRADED",
        workflow="translate",
        conditions=spec.conditions,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)

    return {
        "workflow": "translate",
        "grade": record.grade,
        "unproved": True,
        "target_file": lean_target,
        "target_decl": spec.target_decl,
        "typecheck_passed": seele_ev.passed,
        "vacuity_audit_passed": vacuity_verdict.passed,
        "record_hash": record.record_hash,
    }
