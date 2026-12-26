"""MerLean Heavy unified engine: auto_research, formalize, prove, and translate."""

from __future__ import annotations

import asyncio
import hashlib
import re
from contextlib import AsyncExitStack
from typing import Any

from hmz.flows import (
    Agent,
    EnvFileNotFound,
    FilesEnvMixin,
    FlowContext,
    OutputSchemaError,
    ShellEnvMixin,
)

from _core.plan_store import PlanNode, PlanStore
from _core.research_grade import (
    AnchorMismatchError,
    GradeEngine,
    GradeLevel,
    GradeRecord,
    WorkflowKind,
    normalize_signature,
)
from _seele.native import fingerprints
from _seele.runtime import (
    NativeVerificationError,
    SeeleBuildResult,
    SeeleClient,
    SeeleMessage,
    SeeleSearchResult,
)
from _workflows.prover_tools import (
    bind_prover_build_context,
    preflight_certificate_source,
)
from _workflows.schemas import (
    AuditVerdict,
    CompileFixReport,
    ExploreReport,
    FormalizationSpec,
    RoutePitch,
    run_structured,
)
from _workflows.submission import (
    ROOT,
    SubmissionError,
    mask_lean,
    module_name,
    preflight,
    preflight_solution,
    verify_ds_types,
    wire_submission,
)

PLAN_STORE_PATH = ".merlean/plan_store.json"
GRADE_RECORD_PATH = ".merlean/grade_record.json"
_NATIVE_FAILURE = "native Stock Lean verification failed"

DEFAULT_HEAVY_ANGLES: tuple[str, ...] = (
    "algebraic-identity",
    "induction-recursion",
    "extremal-exchange",
)

_DECL_BOUNDARY_RE = re.compile(
    r"(?m)^[ \t]*(?:set_option\s+[^\n]+?\s+in\s+)*(?:@\[[^\]]*\]\s+)*"
    r"(?:set_option\s+[^\n]+?\s+in\s+)*"
    r"(?:(?:noncomputable|private|protected|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|axiom|opaque|structure|class|inductive|end|namespace|section)\b"
    r"(?:\s+([A-Za-z0-9_.']+))?"
)
_SORRY_TOKEN_RE = re.compile(r"\b(?:sorry|admit)\b")


def _strip_lean_comments(source: str) -> str:
    """Strip ``/- ... -/`` block comments and ``-- ...`` line comments preserving newlines."""
    return mask_lean(source, strings=False)


def _split_decl_header(chunk: str) -> str | None:
    """Return text before the declaration's body ``:=`` (skipping ``let ... := ...`` in types)."""
    depth = 0
    in_let_lhs = False
    i = 0
    n = len(chunk)
    while i < n:
        ch = chunk[i]
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if chunk.startswith(":=", i):
                if in_let_lhs:
                    in_let_lhs = False
                    i += 2
                    continue
                return chunk[:i]
            if (i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] == "_")) and (
                chunk.startswith("let", i)
                and (i + 3 < n and not (chunk[i + 3].isalnum() or chunk[i + 3] == "_"))
            ):
                in_let_lhs = True
                i += 3
                continue
        i += 1
    return None


def _extract_anchored_decls(source: str) -> list[tuple[str, str]]:
    """Extract ``(decl_name, canonical_signature)`` across single- or multi-line declarations."""
    cleaned = _strip_lean_comments(source)
    matches = list(_DECL_BOUNDARY_RE.finditer(cleaned))
    decls: list[tuple[str, str]] = []
    for idx, match in enumerate(matches):
        kind = match.group(1)
        name = match.group(2)
        if kind not in ("theorem", "lemma", "def") or not name:
            continue
        body_start = match.end()
        body_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        header_rest = _split_decl_header(cleaned[body_start:body_end])
        if header_rest is None:
            continue
        sig = normalize_signature(f"{kind} {name}{header_rest}")
        decls.append((name, sig))
    return decls


def _decl_exists_in_source(source: str, decl_name: str) -> bool:
    """Return True if ``decl_name`` (short or qualified) matches a theorem/lemma/def in ``source``."""
    if not decl_name:
        return True
    decl_names = [name for name, _ in _extract_anchored_decls(source)]
    return any(
        d == decl_name or decl_name.endswith(f".{d}") or d.endswith(f".{decl_name}")
        for d in decl_names
    )


async def _cold_audit(
    auditor: Agent,
    *,
    lens: str,
    prompt: str,
    env: Any,
) -> AuditVerdict:
    session = await auditor.spawn()
    try:
        verdict = await run_structured(
            auditor,
            f"AUDIT LENS: {lens}\n\n{prompt}",
            session=session,
            env=env,
            output_schema=AuditVerdict,
        )
    except OutputSchemaError:
        return AuditVerdict(
            lens=lens,
            passed=False,
            summary=f"{lens} audit returned no valid verdict after retry",
        )
    return verdict.model_copy(update={"lens": lens})


async def _verify_on_disk_file_anchors(
    lean_file: str,
    *,
    workspace: FilesEnvMixin,
    grade_engine: GradeEngine,
    require_present: bool = False,
    state_lock: asyncio.Lock | None = None,
) -> set[str]:
    """Verify any frozen anchors belonging to ``lean_file`` against the current file on disk."""
    file_anchors = [
        a for a in grade_engine.anchors.values() if a.lean_file == lean_file
    ]
    if not file_anchors:
        return set()
    try:
        raw = (await workspace.read(lean_file)).decode("utf-8")
    except EnvFileNotFound:
        if require_present:
            raise AnchorMismatchError(f"frozen file missing: {lean_file}") from None
        return set()
    disk_decls = dict(_extract_anchored_decls(raw))
    verified: set[str] = set()
    async with AsyncExitStack() as stack:
        if state_lock is not None:
            await stack.enter_async_context(state_lock)
        for anchor in file_anchors:
            if anchor.decl_name in disk_decls:
                grade_engine.verify_anchor(
                    anchor.decl_name, disk_decls[anchor.decl_name]
                )
                verified.add(anchor.decl_name)
            elif require_present and not anchor.signature.startswith("file "):
                raise AnchorMismatchError(
                    f"frozen declaration {anchor.decl_name!r} missing from {lean_file!r}"
                )
    return verified


async def _build_node(
    node: PlanNode,
    workspace: FilesEnvMixin,
    seele: SeeleClient,
    plan_store: PlanStore,
    file_locks: dict[str, asyncio.Lock],
    *,
    force: bool = False,
    check_nanoda: bool = False,
) -> SeeleBuildResult:
    """Bind split receipts to the actual import closure, including unplanned helpers.

    The caller owns the node's file lock. Helpers briefly take the root lock
    too, never the reverse. Separate helper builds can proceed concurrently.
    """
    path = node.lean_file.strip().removeprefix("./")
    is_root_like = path in (ROOT, "Solution.lean") or node.node_class == "TARGET"
    effective_nanoda = is_root_like or check_nanoda
    if path != ROOT and path != "Solution.lean" and not path.startswith("Submission/"):
        return await seele.build(
            path, stock=True, force=force, check_nanoda=effective_nanoda
        )
    try:
        if path == ROOT:
            closure = await wire_submission(workspace, plan_store, node)
        elif path == "Solution.lean":
            proxy_root = node.model_copy(update={"lean_file": ROOT})
            async with file_locks.setdefault(ROOT, asyncio.Lock()):
                closure = await wire_submission(workspace, plan_store, proxy_root)
        else:
            async with file_locks.setdefault(ROOT, asyncio.Lock()):
                closure = await wire_submission(workspace, plan_store, node)
        watched = set(closure) | {path}
        if path in (ROOT, "Solution.lean"):
            watched.update({ROOT, "Solution.lean"})
        snapshot = {f: await workspace.read(f) for f in sorted(watched)}
        if path in (ROOT, "Solution.lean"):
            preflight(ROOT, snapshot[ROOT].decode("utf-8"))
            preflight_solution(snapshot["Solution.lean"].decode("utf-8"))
            source = snapshot[path].decode("utf-8")
        else:
            source = snapshot[path].decode("utf-8")
            preflight(path, source)
        if not _decl_exists_in_source(source, node.lean_decl):
            raise SubmissionError(f"missing declaration {node.lean_decl} in {path}")
        req_paths = (
            tuple(dict.fromkeys(["Solution.lean", *closure]))
            if path in (ROOT, "Solution.lean")
            else tuple(closure)
        )
        build_target = ROOT if path == "Solution.lean" else path
        result = await seele.build(
            build_target,
            stock=True,
            force=force,
            required_paths=req_paths,
            check_nanoda=effective_nanoda,
        )
        for f, data in snapshot.items():
            cur = await workspace.read(f)
            if cur != data:
                return SeeleBuildResult(
                    status="failed",
                    error=f"{f} changed during build, recheck required",
                    error_kind="stale",
                )
        return result
    except (SubmissionError, EnvFileNotFound) as exc:
        return SeeleBuildResult(status="failed", error=str(exc), error_kind="verdict")


def _search_context(result: SeeleSearchResult) -> list[dict[str, str]]:
    """Pre-inject only bounded Mathlib signatures, never previous submissions."""
    return [
        {"module": h.module, "name": h.name, "signature": h.signature[:200]}
        for h in result.hits
        if h.source == "mathlib"
        and h.module.split(".")[0] in {"Mathlib", "Init", "Std"}
    ][:8]


def _diagnostics(build: SeeleBuildResult) -> list[str]:
    return ([build.error] if build.error else []) + [
        f"{m.severity} {m.file}:{m.line}:{m.column}: {m.text}"
        for m in build.all_messages[:30]
    ] or ["seele build failed"]


async def _invalidate_stale(workspace: FilesEnvMixin, store: PlanStore) -> set[str]:
    """Check each file once, including unplanned imports and pinned Lake inputs."""
    proved = [n for n in store.nodes.values() if n.status == "PROVED"]
    current = await fingerprints(
        workspace, {f for n in proved for f in n.native_inputs}
    )
    changed = {
        n.id
        for n in proved
        if (
            not n.proof_hash
            or not n.native_inputs.get(n.lean_file.removeprefix("./"))
            or any(current[f] != digest for f, digest in n.native_inputs.items())
            or any(
                dep not in store.nodes or store.get_node(dep).status != "PROVED"
                for dep in n.deps
            )
        )
    }
    invalid = store.invalidate_proofs(changed)
    if invalid:
        await store.save_to_env(workspace, PLAN_STORE_PATH)
    return invalid


async def _accept_native(
    node: PlanNode,
    build: SeeleBuildResult,
    workspace: FilesEnvMixin,
    store: PlanStore,
    grade: GradeEngine,
    summary: str,
) -> bool:
    """Commit only the module version checked by both native verifiers."""
    if build.is_clean_kernel_proof and not build.native_inputs.get(
        node.lean_file.removeprefix("./")
    ):
        build = SeeleBuildResult(
            status="failed",
            error="missing native Stock Lean receipt",
            native_failed=True,
        )
    ev = grade.verify_seele_evidence(build, summary=summary)
    if ev.passed:
        await _invalidate_stale(workspace, store)
        if any(store.get_node(d).status != "PROVED" for d in node.deps) or (
            await fingerprints(workspace, set(build.native_inputs))
            != build.native_inputs
        ):
            node.status = "INVALIDATED"
            return False
        proof_hash = hashlib.sha256(f"{node.id}:{ev.digest}".encode()).hexdigest()
        store.mark_proved(
            node.id, proof_hash=proof_hash, native_inputs=build.native_inputs
        )
        await store.save_to_env(workspace, PLAN_STORE_PATH)
        return True
    if build.error_kind == "stale":
        node.status = "INVALIDATED"
    elif build.native_failed:
        store.mark_failed(
            node.id, reason=_NATIVE_FAILURE, diagnostics=_diagnostics(build)
        )
        await store.save_to_env(workspace, PLAN_STORE_PATH)
    return False


def _raise_native_failure(store: PlanStore, targets: set[str]) -> None:
    latest = {f.node_id: f for f in store.failures}
    for nid in sorted(targets):
        if nid not in store.nodes:
            continue
        node = store.get_node(nid)
        failure = latest.get(nid)
        if node.status == "FAILED" and failure and failure.reason == _NATIVE_FAILURE:
            raise NativeVerificationError(
                f"{nid}: {failure.reason}: " + "\n".join(failure.diagnostics)
            )
    for nid in sorted(targets & store.nodes.keys()):
        if store.get_node(nid).status == "INVALIDATED":
            raise NativeVerificationError(f"{nid}: stale native Stock Lean receipt")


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
    prover_sem: asyncio.Semaphore | None = None,
    state_lock: asyncio.Lock | None = None,
    max_attempts: int = 6,
    is_target: bool = False,
    target_decl: str | None = None,
    require_disk_anchors: bool = False,
) -> bool:
    """Compile-fix a single READY node with per-file write fencing and Seele verification."""
    if node.lean_file.startswith("Submission/"):
        module_name(node.lean_file)
    lock = file_locks.setdefault(node.lean_file, asyncio.Lock())
    async with lock:
        async with AsyncExitStack() as init_stack:
            if state_lock is not None:
                await init_stack.enter_async_context(state_lock)
            plan_store.mark_in_progress(node.id)
        last_diagnostics: list[str] = []

        # Fast-path: verify pre-existing 0-sorry files BEFORE acquiring an LLM prover slot
        # so already-proved leaf files never block behind multi-hour prover turns.
        if node.lean_file:
            try:
                existing_raw = (await workspace.read(node.lean_file)).decode("utf-8")
            except EnvFileNotFound:
                existing_raw = None
            if (
                existing_raw is not None
                and not _SORRY_TOKEN_RE.search(_strip_lean_comments(existing_raw))
                and _decl_exists_in_source(existing_raw, node.lean_decl)
            ):
                await _verify_on_disk_file_anchors(
                    node.lean_file,
                    workspace=workspace,
                    grade_engine=grade_engine,
                    require_present=require_disk_anchors,
                    state_lock=state_lock,
                )
                pre_build = await _build_node(
                    node,
                    workspace,
                    seele,
                    plan_store,
                    file_locks,
                    check_nanoda=is_target,
                )
                for adapted_f in pre_build.adapted_files:
                    await _verify_on_disk_file_anchors(
                        adapted_f,
                        workspace=workspace,
                        grade_engine=grade_engine,
                        require_present=require_disk_anchors,
                        state_lock=state_lock,
                    )
                async with AsyncExitStack() as pre_stack:
                    if state_lock is not None:
                        await pre_stack.enter_async_context(state_lock)
                    if await _accept_native(
                        node,
                        pre_build,
                        workspace,
                        plan_store,
                        grade_engine,
                        f"preexisting node={node.id} file={node.lean_file}",
                    ):
                        return True
                    if node.status in ("FAILED", "INVALIDATED"):
                        return False
                last_diagnostics = _diagnostics(pre_build)
            elif node.lean_file == ROOT:
                # The prover must see child names even when the starter has holes.
                try:
                    await wire_submission(workspace, plan_store, node)
                except SubmissionError as exc:
                    last_diagnostics = [str(exc)]

        async with AsyncExitStack() as sem_stack:
            if prover_sem is not None:
                await sem_stack.enter_async_context(prover_sem)

            search_res = await seele.search(
                f"{node.lean_decl} {node.statement}", top_k=8, timeout=5
            )
            async with AsyncExitStack() as read_stack:
                if state_lock is not None:
                    await read_stack.enter_async_context(state_lock)
                plan_hits = plan_store.search(node.statement, limit=5)
                dep_context = [
                    (n.lean_decl, n.lean_file)
                    for n in (plan_store.get_node(d) for d in node.deps)
                ]
                file_anchors = [
                    a.signature
                    for a in grade_engine.anchors.values()
                    if a.lean_file == node.lean_file
                ]
            seele_env_str = seele.shell_env_assignment()
            guard_notice = seele.anti_copy_prompt_notice()
            scout_hint = ""
            is_root_like = (
                is_target
                or node.lean_file.strip().removeprefix("./") in (ROOT, "Solution.lean")
                or node.node_class == "TARGET"
            )

            for attempt in range(1, max(1, max_attempts) + 1):
                session = await prover.spawn()
                prompt = (
                    f"FILE: {node.lean_file}\n"
                    f"STATEMENT_ID: {node.id}\n"
                    f"DECL: {node.lean_decl}\n"
                    f"STATEMENT: {node.statement}\n"
                    f"DEPS: {node.deps}\n"
                    f"PROVED_DEPENDENCIES: {dep_context}\n"
                    f"NODE_CLASS: {node.node_class}\n"
                    f"EXPLORER_HINT: {scout_hint}\n"
                    f"SEELE_ENV: {seele_env_str}\n"
                    f"BUILD_TOOL: lean_build check --file {node.lean_file}\n"
                    f"{guard_notice}"
                    f"AXIOM_POLICY: strict (0 sorry across {node.lean_file}, standard axioms only)\n"
                    f"PLAN_GRAPH_CONTEXT: {plan_hits}\n"
                    f"SEELE_SEARCH_HITS: {_search_context(search_res)}\n"
                )
                if node.lean_file == ROOT:
                    prompt += (
                        "Assemble every remaining hole in this file from the proved dependencies. "
                        "Keep all frozen declarations. Solution.lean is protected.\n"
                    )
                if file_anchors:
                    prompt += (
                        "ALL_FROZEN_DECLS_IN_FILE:\n"
                        + "\n".join(f"- {sig}" for sig in file_anchors)
                        + "\n"
                    )
                if last_diagnostics:
                    prompt += "\nPREVIOUS SEELE DIAGNOSTICS:\n" + "\n".join(
                        f"- {d}" for d in last_diagnostics
                    )

                async def _heavy_interactive_check(
                    req_path: str, force: bool
                ) -> tuple[SeeleBuildResult, bool]:
                    norm_req = req_path.strip().removeprefix("./")
                    if norm_req == node.lean_file.strip().removeprefix("./"):
                        try:
                            await _verify_on_disk_file_anchors(
                                node.lean_file,
                                workspace=workspace,
                                grade_engine=grade_engine,
                                require_present=require_disk_anchors,
                                state_lock=state_lock,
                            )
                        except AnchorMismatchError as exc:
                            return (
                                SeeleBuildResult(
                                    status="failed",
                                    clean=False,
                                    error_kind="verdict",
                                    error=str(exc),
                                    messages=[
                                        SeeleMessage(
                                            severity="error",
                                            file=node.lean_file,
                                            text=str(exc),
                                        )
                                    ],
                                ),
                                is_root_like,
                            )
                        res = await _build_node(
                            node,
                            workspace,
                            seele,
                            plan_store,
                            file_locks,
                            force=force,
                            check_nanoda=is_target,
                        )
                        for adapted_f in res.adapted_files:
                            await _verify_on_disk_file_anchors(
                                adapted_f,
                                workspace=workspace,
                                grade_engine=grade_engine,
                                require_present=require_disk_anchors,
                                state_lock=state_lock,
                            )
                        return res, is_root_like

                    try:
                        raw_other = (await workspace.read(norm_req)).decode("utf-8")
                        preflight_certificate_source(norm_req, raw_other)
                    except EnvFileNotFound:
                        pass
                    except SubmissionError as exc:
                        return (
                            SeeleBuildResult(
                                status="failed",
                                clean=False,
                                error_kind="verdict",
                                error=str(exc),
                                messages=[
                                    SeeleMessage(
                                        severity="error", file=norm_req, text=str(exc)
                                    )
                                ],
                            ),
                            norm_req in (ROOT, "Solution.lean"),
                        )
                    need_nanoda = norm_req in (ROOT, "Solution.lean")
                    res = await seele.build(
                        norm_req, stock=True, force=force, check_nanoda=need_nanoda
                    )
                    return res, need_nanoda

                with bind_prover_build_context(
                    target_file=node.lean_file,
                    seele=seele,
                    check_fn=_heavy_interactive_check,
                ):
                    report = await run_structured(
                        prover,
                        prompt,
                        session=session,
                        env=workspace,
                        output_schema=CompileFixReport,
                    )

                # Enforce theorem-face anchor lock on on-disk source (and report fallback when file is virtual).
                verified_on_disk = await _verify_on_disk_file_anchors(
                    node.lean_file,
                    workspace=workspace,
                    grade_engine=grade_engine,
                    require_present=require_disk_anchors,
                    state_lock=state_lock,
                )
                if (
                    target_decl
                    and node.lean_decl == target_decl
                    and target_decl not in verified_on_disk
                    and report.signature.strip()
                    and target_decl in grade_engine.anchors
                ):
                    async with AsyncExitStack() as anchor_stack:
                        if state_lock is not None:
                            await anchor_stack.enter_async_context(state_lock)
                        grade_engine.verify_anchor(target_decl, report.signature)

                build_res = await _build_node(
                    node,
                    workspace,
                    seele,
                    plan_store,
                    file_locks,
                    check_nanoda=is_target,
                )
                for adapted_f in build_res.adapted_files:
                    await _verify_on_disk_file_anchors(
                        adapted_f,
                        workspace=workspace,
                        grade_engine=grade_engine,
                        require_present=require_disk_anchors,
                        state_lock=state_lock,
                    )
                async with AsyncExitStack() as ev_stack:
                    if state_lock is not None:
                        await ev_stack.enter_async_context(state_lock)
                    if await _accept_native(
                        node,
                        build_res,
                        workspace,
                        plan_store,
                        grade_engine,
                        f"node={node.id} attempt={attempt} file={node.lean_file}",
                    ):
                        return True
                    if node.status in ("FAILED", "INVALIDATED"):
                        return False

                last_diagnostics = _diagnostics(build_res)

                # Consult read-only explorer scout when stuck before final retry.
                if explorer is not None and attempt == max_attempts - 1:
                    exp_session = await explorer.spawn()
                    exp_report = await run_structured(
                        explorer,
                        f"TOPIC: unblock Lean 4 proof for {node.lean_decl}\n"
                        f"SEELE_ENV: {seele_env_str}\n"
                        f"{guard_notice}"
                        f"STATEMENT: {node.statement}\n"
                        f"DIAGNOSTICS: {last_diagnostics}",
                        session=exp_session,
                        env=workspace,
                        output_schema=ExploreReport,
                    )
                    scout_hint = exp_report.answer[:2000]
                    async with AsyncExitStack() as note_stack:
                        if state_lock is not None:
                            await note_stack.enter_async_context(state_lock)
                        plan_store.add_note(
                            topic=f"explore:{node.id}",
                            content=exp_report.answer,
                            kind="belief",
                            evidence="; ".join(exp_report.evidence),
                            node_ids=[node.id],
                        )

            async with AsyncExitStack() as fail_stack:
                if state_lock is not None:
                    await fail_stack.enter_async_context(state_lock)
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
    max_parallel_nodes: int = 8,
    max_compile_attempts: int = 6,
    max_rounds: int | None = None,
    route_id: str | None = None,
    target_decl: str | None = None,
    require_disk_anchors: bool = False,
) -> bool:
    """Dispatch READY plan nodes dynamically without wave barriers until cone closure."""
    file_locks: dict[str, asyncio.Lock] = {}
    state_lock = asyncio.Lock()
    prover_sem = asyncio.Semaphore(max(1, max_parallel_nodes))

    cone = set(plan_store.dependency_cone(target_id))
    # A crash may have persisted a sibling in progress. No old task owns it now.
    for nid in cone:
        if nid in plan_store.nodes and plan_store.get_node(nid).status == "IN_PROGRESS":
            plan_store.get_node(nid).status = "PENDING"

    # A legacy PROVED bit or a prior root receipt cannot certify this invocation.
    await _invalidate_stale(workspace, plan_store)
    if plan_store.is_cone_proved(target_id):
        plan_store.invalidate_proofs({target_id})
        await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    attempted: set[str] = set()
    in_flight: dict[asyncio.Task[bool], str] = {}
    max_passes = max(1, len(cone) + 1 if max_rounds is None else max_rounds)

    for _ in range(max_passes):
        any_proved_in_pass = False

        async def _enqueue_ready(
            seen: set[str] = attempted,
            running: dict[asyncio.Task[bool], str] = in_flight,
        ) -> None:
            async with state_lock:
                candidates = [
                    n
                    for n in plan_store.ready_nodes(route_id=route_id)
                    if n.id in cone and n.id not in seen
                ]
                # Long proofs start first while preexisting leaves fast-path immediately.
                candidates.sort(key=lambda n: n.node_class not in ("CITED", "NOVEL"))
                for cand in candidates:
                    seen.add(cand.id)
                    plan_store.mark_in_progress(cand.id)
                    task = asyncio.create_task(
                        _prove_node_with_fence(
                            cand,
                            prover=prover,
                            explorer=explorer,
                            workspace=workspace,
                            seele=seele,
                            plan_store=plan_store,
                            grade_engine=grade_engine,
                            file_locks=file_locks,
                            prover_sem=prover_sem,
                            state_lock=state_lock,
                            max_attempts=max_compile_attempts,
                            is_target=cand.id == target_id,
                            target_decl=target_decl,
                            require_disk_anchors=require_disk_anchors,
                        )
                    )
                    running[task] = cand.id

        await _enqueue_ready()
        if not in_flight:
            break

        try:
            while in_flight:
                done, _ = await asyncio.wait(
                    in_flight.keys(), return_when=asyncio.FIRST_COMPLETED
                )
                for finished in done:
                    in_flight.pop(finished, None)
                    if finished.result():
                        any_proved_in_pass = True
                if plan_store.is_cone_proved(target_id):
                    for pending in list(in_flight.keys()):
                        pending.cancel()
                    if in_flight:
                        await asyncio.gather(*in_flight.keys(), return_exceptions=True)
                    in_flight.clear()
                    break
                await _enqueue_ready()
        except BaseException:
            for pending in list(in_flight.keys()):
                pending.cancel()
            if in_flight:
                await asyncio.gather(*in_flight.keys(), return_exceptions=True)
            raise

        # All writers have drained. A concurrent sibling, import wiring or a
        # later prover turn can have changed a previously verified helper.
        await _invalidate_stale(workspace, plan_store)
        await plan_store.save_to_env(workspace, PLAN_STORE_PATH)
        if plan_store.is_cone_proved(target_id):
            break
        retry = {
            nid
            for nid in attempted
            if plan_store.get_node(nid).status in ("INVALIDATED", "READY")
        }
        if not retry and not any_proved_in_pass:
            break
        attempted.difference_update(retry)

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
    target_files: tuple[str, ...] = (),
    max_parallel_routes: int = 3,
    max_parallel_nodes: int = 8,
    max_compile_attempts: int = 6,
) -> dict[str, Any]:
    """MerLean Heavy auto-research: Phase A target freeze + Phase B multi-route portfolio racing to GOLD."""
    state = ctx.state
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-heavy"
    )
    grade_engine = GradeEngine(strict_axioms=True)
    seele_env_str = seele.shell_env_assignment()
    guard_notice = seele.anti_copy_prompt_notice()

    existing_target_decls: list[tuple[str, str, str]] = []
    for file_path in target_files:
        try:
            raw = (await workspace.read(file_path)).decode("utf-8")
        except EnvFileNotFound:
            raise AnchorMismatchError(f"missing starter target {file_path}") from None
        for decl_name, sig in _extract_anchored_decls(raw):
            grade_engine.freeze_anchor(
                decl_name=decl_name,
                lean_file=file_path,
                signature=sig,
            )
            existing_target_decls.append((file_path, decl_name, sig))

    if existing_target_decls and state is not None:
        # Keep the initial face across resume, even if the disk has changed.
        frozen = {a.decl_name: a.signature_hash for a in grade_engine.anchors.values()}
        if "starter_hashes" in state:
            if any(frozen.get(k) != v for k, v in state["starter_hashes"].items()):
                raise AnchorMismatchError("starter declarations changed since Phase A")
        else:
            state["starter_hashes"] = frozen

    # Phase A: Faithful formalization & target freeze (resumable)
    if state is not None and "formalization" in state:
        spec = FormalizationSpec.model_validate(state["formalization"])
    else:
        planner_session = await planner.spawn()
        planner_prompt = (
            f"PHASE A — FAITHFUL FORMALIZATION\n"
            f"SEELE_ENV: {seele_env_str}\n"
            f"{guard_notice}\n"
            f"TASK:\n{task}\n\n"
        )
        if existing_target_decls:
            frozen_lines = "\n".join(
                f"- [{fp}] {dn}: {sig}" for fp, dn, sig in existing_target_decls
            )
            planner_prompt += (
                f"EXISTING_TARGET_FILES: {list(target_files)}\n"
                f"FROZEN_STARTER_DECLARATIONS:\n{frozen_lines}\n\n"
                "Do NOT modify frozen starter signatures or protected benchmark files. "
                "Keep target_file pointing to the existing target file and decompose helper "
                "lemmas so closing the DAG resolves all sorry obligations in EXISTING_TARGET_FILES.\n\n"
            )
        if ROOT in target_files:
            planner_prompt += (
                "Plan the whole Submission.lean proof under a single target. Use only plain "
                "Submission/Name.lean files for helpers and list all dependency IDs. "
                "Use qualified Submission declarations, single-line child types in the frozen "
                "Mathlib and ChallengeDeps context, and no LeanPool imports. "
                "Classify ROUTINE, COMPUTATION, NOVEL or CITED. Cite sources for CITED steps. "
                "The flow will import child modules before project builds.\n"
            )
        planner_prompt += (
            "Produce the exact Lean 4 target signature, any public conditions, "
            "and the initial proof-plan DAG nodes."
        )
        spec = await run_structured(
            planner,
            planner_prompt,
            session=planner_session,
            env=workspace,
            output_schema=FormalizationSpec,
        )
        if state is not None:
            state["formalization"] = spec.model_dump()

    for file_path in target_files:
        await _verify_on_disk_file_anchors(
            file_path,
            workspace=workspace,
            grade_engine=grade_engine,
            require_present=True,
        )

    if not existing_target_decls or spec.target_file not in target_files:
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

    if ROOT in target_files:
        if (
            spec.target_file != ROOT
            or plan_store.get_node(spec.target_id).lean_file != ROOT
        ):
            raise AnchorMismatchError("the target must stay in Submission.lean")
        for item in spec.nodes:
            stored = plan_store.get_node(item.id)
            if (stored.statement, stored.lean_decl, stored.lean_file, stored.deps) != (
                item.statement,
                item.lean_decl,
                item.lean_file,
                list(dict.fromkeys(item.deps)),
            ):
                raise AnchorMismatchError(f"plan drift for {item.id}")
            if item.lean_file != ROOT:
                module_name(item.lean_file)
        # Check frozen type keys for every submission, independent of theorem names.
        verify_ds_types(plan_store)
        await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    # Phase A cold-start faithfulness check (resumable)
    if state is not None and "faithfulness_audit" in state:
        faith_verdict = AuditVerdict.model_validate(state["faithfulness_audit"])
    else:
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
        if state is not None:
            state["faithfulness_audit"] = faith_verdict.model_dump()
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
            return await run_structured(
                explorer,
                f"SEELE_ENV: {seele_env_str}\n"
                f"{guard_notice}"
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
        require_disk_anchors=bool(existing_target_decls),
    )

    # Ensure every explicitly requested target_file builds cleanly with intact anchors.
    requested_inputs = []
    if cone_proved and target_files:
        for file_path in target_files:
            await _verify_on_disk_file_anchors(
                file_path,
                workspace=workspace,
                grade_engine=grade_engine,
                require_present=True,
            )
            target_node = plan_store.get_node(spec.target_id)
            build_res = (
                await _build_node(
                    target_node,
                    workspace,
                    seele,
                    plan_store,
                    {},
                    check_nanoda=True,
                )
                if file_path == target_node.lean_file
                else await seele.build(file_path, stock=True, check_nanoda=True)
            )
            for adapted_f in build_res.adapted_files:
                await _verify_on_disk_file_anchors(
                    adapted_f,
                    workspace=workspace,
                    grade_engine=grade_engine,
                    require_present=True,
                )
            ev = grade_engine.verify_seele_evidence(
                build_res,
                summary=f"heavy target_file={file_path}",
            )
            if not ev.passed or not build_res.native_inputs.get(
                file_path.removeprefix("./")
            ):
                plan_store.mark_failed(
                    spec.target_id,
                    reason=_NATIVE_FAILURE,
                    diagnostics=_diagnostics(build_res),
                )
                await plan_store.save_to_env(workspace, PLAN_STORE_PATH)
                cone_proved = False
                break
            requested_inputs.append(build_res.native_inputs)

    # Cold-start GOLD semantic audits
    audits_passed, audit_conditions = await _run_gold_audits(
        auditor,
        task=task,
        target_id=spec.target_id,
        workspace=workspace,
        grade_engine=grade_engine,
        include_decomposition=True,
    )

    await _invalidate_stale(workspace, plan_store)
    # Explicit target files can be outside the plan. Bind their receipts to
    # the same post-audit bytes as the main dependency cone.
    current = await fingerprints(
        workspace, {p for inputs in requested_inputs for p in inputs}
    )
    if any(
        current[p] != digest
        for inputs in requested_inputs
        for p, digest in inputs.items()
    ):
        plan_store.invalidate_proofs({spec.target_id})
    cone_proved = cone_proved and plan_store.is_cone_proved(spec.target_id)
    merged_conditions = list(
        dict.fromkeys(
            [*spec.conditions, *faith_verdict.conditions_detected, *audit_conditions]
        )
    )
    # Helper builds can pass while the target is still open. Require target
    # closure for a Lean certificate and a real skeptic pass for every grade.
    final_grade: GradeLevel = "UNGRADED"
    if grade_engine.has_passing_evidence("skeptic_audit"):
        if cone_proved and grade_engine.has_passing_evidence("seele_build"):
            final_grade = "GOLD" if audits_passed and faith_verdict.passed else "SILVER"
        elif audits_passed:
            final_grade = "BRONZE"

    record: GradeRecord = grade_engine.record_grade(
        target_id=spec.target_id,
        grade=final_grade,
        workflow="heavy",
        conditions=merged_conditions,
        plan_store=plan_store if final_grade == "GOLD" else None,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    _raise_native_failure(plan_store, set(plan_store.dependency_cone(spec.target_id)))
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
    max_parallel_nodes: int = 8,
    max_compile_attempts: int = 6,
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
        spec = await run_structured(
            planner,
            f"EXTRACT SUPPLIED PROOF INTO FORMAL PLAN DAG\n"
            f"SEELE_ENV: {seele.shell_env_assignment()}\n"
            f"{seele.anti_copy_prompt_notice()}\n"
            f"SOURCE:\n{task}\n\n"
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

    await _invalidate_stale(workspace, plan_store)
    cone_proved = cone_proved and plan_store.is_cone_proved(spec.target_id)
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

    _raise_native_failure(plan_store, set(plan_store.dependency_cone(spec.target_id)))
    return {
        "workflow": "formalize",
        "grade": record.grade,
        "target_id": spec.target_id,
        "cone_proved": cone_proved,
        "audits_passed": audits_passed,
        "conditions": record.conditions,
        "record_hash": record.record_hash,
    }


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
    max_parallel_nodes: int = 8,
    max_compile_attempts: int = 6,
) -> dict[str, Any]:
    """Fill sorry/admit in existing Lean 4 files while preserving anchored signatures."""
    state = ctx.state
    plan_store = await PlanStore.load_from_env(
        workspace, PLAN_STORE_PATH, project_id="merlean-prove"
    )
    grade_engine = GradeEngine(strict_axioms=True)
    # Resume through the same native fast path as any other on-disk file.
    # A journal entry cannot stand in for today's compiler verdict.
    await _invalidate_stale(workspace, plan_store)
    if state is not None:
        state["proved_files"] = []
    file_nodes: dict[str, list[PlanNode]] = {}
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
            stored = plan_store.get_node(node_id)
            if stored.lean_file != file_path or normalize_signature(
                stored.statement
            ) != normalize_signature(sig):
                raise AnchorMismatchError(
                    f"conflicting file or signature for {decl_name}"
                )
            file_nodes.setdefault(file_path, []).append(stored)
        anchored_files.append(file_path)

    file_locks: dict[str, asyncio.Lock] = {}
    state_lock = asyncio.Lock()
    prover_sem = asyncio.Semaphore(max(1, max_parallel_nodes))

    requested = {n.id for nodes in file_nodes.values() for n in nodes}
    for saved in plan_store.nodes.values():
        if (
            saved.id.startswith("prove:")
            and saved.lean_file in target_files
            and saved.id not in requested
        ):
            raise AnchorMismatchError(f"missing frozen declaration {saved.lean_decl}")
    plan_store.invalidate_proofs(requested)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    async def _prove_one_file(file_path: str) -> bool:
        nodes = file_nodes[file_path]
        first = nodes[0]
        for node in nodes:
            if node != first:
                # One module can contain many declarations. Reuse a native pass
                # only while all its exact inputs and every anchor still match.
                await _verify_on_disk_file_anchors(
                    file_path,
                    workspace=workspace,
                    grade_engine=grade_engine,
                    require_present=True,
                    state_lock=state_lock,
                )
                async with state_lock:
                    await _invalidate_stale(workspace, plan_store)
                    if first.status != "PROVED":
                        return False
                    plan_store.mark_proved(
                        node.id,
                        proof_hash=hashlib.sha256(
                            f"{node.id}:{first.proof_hash}".encode()
                        ).hexdigest(),
                        native_inputs=first.native_inputs,
                    )
                continue
            ok = await _prove_node_with_fence(
                node,
                prover=prover,
                explorer=explorer,
                workspace=workspace,
                seele=seele,
                plan_store=plan_store,
                grade_engine=grade_engine,
                file_locks=file_locks,
                prover_sem=prover_sem,
                state_lock=state_lock,
                max_attempts=max_compile_attempts,
                is_target=True,
                target_decl=node.lean_decl,
                require_disk_anchors=True,
            )
            if not ok:
                return False
        return True

    pending = set(anchored_files)
    for _ in range(len(pending) + 1):
        if not pending:
            break
        await asyncio.gather(*(_prove_one_file(fp) for fp in sorted(pending)))
        await _invalidate_stale(workspace, plan_store)
        pending = {
            fp
            for fp, nodes in file_nodes.items()
            if any(n.status in ("INVALIDATED", "READY") for n in nodes)
            and not any(n.status == "FAILED" for n in nodes)
        }

    target_id = next((nodes[0].id for nodes in file_nodes.values()), "prove:empty")
    audits_passed, audit_conditions = await _run_gold_audits(
        auditor,
        task=task,
        target_id=target_id,
        workspace=workspace,
        grade_engine=grade_engine,
        include_decomposition=False,
    )

    await _invalidate_stale(workspace, plan_store)
    completed = {
        fp
        for fp, nodes in file_nodes.items()
        if all(n.status == "PROVED" for n in nodes)
    }
    if state is not None:
        state["proved_files"] = sorted(completed)
    all_proved = bool(completed) and completed == set(target_files)
    grade = "GOLD" if (all_proved and anchored_files and audits_passed) else "UNGRADED"
    record = grade_engine.record_grade(
        target_id=target_id,
        grade=grade,
        workflow="prove",
        conditions=audit_conditions,
    )
    await GradeEngine.save_record_to_env(workspace, GRADE_RECORD_PATH, record)
    await plan_store.save_to_env(workspace, PLAN_STORE_PATH)

    _raise_native_failure(plan_store, requested)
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
        spec = await run_structured(
            planner,
            f"STATEMENT-ONLY TRANSLATION (NO PROOF — USE `sorry` BODY)\n"
            f"SEELE_ENV: {seele.shell_env_assignment()}\n"
            f"{seele.anti_copy_prompt_notice()}\n"
            f"TARGET FILE: {output_file}\n"
            f"SOURCE STATEMENT:\n{task}",
            session=session,
            env=workspace,
            output_schema=FormalizationSpec,
        )
        if state is not None:
            state["translated_spec"] = spec.model_dump()

    lean_target = output_file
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
