"""Interactive ``lean_build`` ReflectiveTool and shared certificate verifier for Prover turns.

Ensures interactive prover compile-fix loops in ``heavy``, ``formalize``, ``prove``,
and ``lite`` run the exact same ``scheme_c_v3`` Stock Lean (+ ``nanoda`` on root /
certificate targets) verification pipeline as Python-side node grading.
"""

from __future__ import annotations

import json
import re
from collections.abc import Awaitable, Callable, Iterator
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from typing import Any

from hmz.flows import EnvFileNotFound, ReflectiveCommand, ReflectiveTool
from pydantic import BaseModel, Field

from _seele.runtime import (
    SeeleBuildResult,
    SeeleClient,
    SeeleMessage,
    _mask_lean_preserve_len,
)
from _workflows.submission import (
    ROOT,
    SubmissionError,
    preflight,
    preflight_solution,
    submission_closure,
)

_CERT_FORBIDDEN_RE = re.compile(
    r"(?<!\.)\b(?:sorry|admit|sorryAx|axiom|opaque|native_decide|unsafe|"
    r"implemented_by|extern|run_cmd|include_str|elabCommand)\b|#eval\b"
)
_CERT_DEBUG_OPT_RE = re.compile(r"\bset_option\s+debug\.")
_CERT_ZERO_HB_RE = re.compile(r"\bset_option\s+(?:synthInstance\.)?maxHeartbeats\s+0\b")
_CERT_LEANPOOL_RE = re.compile(
    r"^\s*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?(?:LeanPool\b|«LeanPool»)",
    re.MULTILINE,
)


def preflight_certificate_source(path: str, source: str) -> None:
    """Reject unsound tokens, debug options, unbounded heartbeats, and LeanPool imports."""
    norm = path.strip().removeprefix("./")
    if norm == ROOT or norm.startswith("Submission/"):
        preflight(norm, source)
        return
    if norm == "Solution.lean":
        preflight_solution(source, path=norm)
        return
    masked = _mask_lean_preserve_len(source.removeprefix("\ufeff"))
    if match := _CERT_FORBIDDEN_RE.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{norm}:{line}: forbidden {match[0]}")
    if match := _CERT_DEBUG_OPT_RE.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{norm}:{line}: forbidden set_option debug.*")
    if match := _CERT_ZERO_HB_RE.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{norm}:{line}: forbidden unbounded maxHeartbeats 0")
    if _CERT_LEANPOOL_RE.search(masked):
        raise SubmissionError(f"{norm}: remove LeanPool import")


async def _read_workspace_text(workspace: Any, rel_path: str) -> str | None:
    read_fn = getattr(workspace, "read", None)
    if not callable(read_fn):
        return None
    try:
        raw = await read_fn(rel_path)
    except EnvFileNotFound:
        return None
    except Exception:
        return None
    return raw.decode("utf-8") if isinstance(raw, bytes) else str(raw)


async def verify_lite_certificate(
    certificate_file: str,
    *,
    workspace: Any,
    seele: SeeleClient,
    force: bool = False,
) -> SeeleBuildResult:
    """Verify a ``lite`` certificate (standalone or Lake ``Submission.lean`` + ``Solution.lean``) with Stock Lean + ``nanoda``."""
    norm = certificate_file.strip().removeprefix("./")
    if norm in ("", "."):
        norm = ROOT

    if norm in (ROOT, "Solution.lean"):
        sub_src = await _read_workspace_text(workspace, ROOT)
        sol_src = await _read_workspace_text(workspace, "Solution.lean")
        if sub_src is None:
            return SeeleBuildResult(
                status="failed",
                clean=False,
                error_kind="verdict",
                error=f"missing {ROOT}",
            )
        if sol_src is None:
            return SeeleBuildResult(
                status="failed",
                clean=False,
                error_kind="verdict",
                error="missing protected Solution.lean for root certificate verification",
            )
        try:
            closure = await submission_closure(workspace, root_path=ROOT)
            preflight_solution(sol_src, path="Solution.lean")
        except SubmissionError as exc:
            return SeeleBuildResult(
                status="failed",
                clean=False,
                error_kind="verdict",
                error=str(exc),
                messages=[SeeleMessage(severity="error", file=norm, text=str(exc))],
            )
        req = tuple(dict.fromkeys(["Solution.lean", *closure]))
        return await seele.build(
            ROOT,
            stock=True,
            force=force,
            required_paths=req,
            check_nanoda=True,
        )

    cert_src = await _read_workspace_text(workspace, norm)
    if cert_src is not None:
        try:
            preflight_certificate_source(norm, cert_src)
        except SubmissionError as exc:
            return SeeleBuildResult(
                status="failed",
                clean=False,
                error_kind="verdict",
                error=str(exc),
                messages=[SeeleMessage(severity="error", file=norm, text=str(exc))],
            )
    return await seele.build(norm, stock=True, force=force, check_nanoda=True)


ProverCheckFn = Callable[[str, bool], Awaitable[tuple[SeeleBuildResult, bool]]]


@dataclass(frozen=True)
class ProverBuildContext:
    target_file: str
    seele: SeeleClient
    check_fn: ProverCheckFn


_PROVER_CTX_VAR: ContextVar[ProverBuildContext | None] = ContextVar(
    "merlean_prover_build_ctx", default=None
)
_ACTIVE_PROVER_CTXS: list[ProverBuildContext] = []


@contextmanager
def bind_prover_build_context(
    *,
    target_file: str,
    seele: SeeleClient,
    check_fn: ProverCheckFn,
) -> Iterator[ProverBuildContext]:
    """Bind the active ``SeeleClient`` + node/certificate verifier for ``lean_build`` CLI calls."""
    ctx = ProverBuildContext(
        target_file=target_file.strip().removeprefix("./"),
        seele=seele,
        check_fn=check_fn,
    )
    token = _PROVER_CTX_VAR.set(ctx)
    _ACTIVE_PROVER_CTXS.append(ctx)
    try:
        yield ctx
    finally:
        _PROVER_CTX_VAR.reset(token)
        for idx in range(len(_ACTIVE_PROVER_CTXS) - 1, -1, -1):
            if _ACTIVE_PROVER_CTXS[idx] is ctx:
                _ACTIVE_PROVER_CTXS.pop(idx)
                break


def _resolve_prover_build_context(requested_file: str) -> ProverBuildContext | None:
    direct = _PROVER_CTX_VAR.get()
    if direct is not None:
        return direct
    if not _ACTIVE_PROVER_CTXS:
        return None
    norm = requested_file.strip().removeprefix("./")
    if norm and norm != ".":
        for ctx in reversed(_ACTIVE_PROVER_CTXS):
            if ctx.target_file == norm:
                return ctx
    return _ACTIVE_PROVER_CTXS[-1]


class LeanBuildCheckArgs(BaseModel):
    file: str = Field(
        default=".",
        description="Workspace-relative Lean file path to verify (or '.' for the assigned target file).",
    )
    force: bool = Field(
        default=False,
        description="Bypass Seele build cache and force fresh Stock Lean verification.",
    )


class LeanBuildSearchArgs(BaseModel):
    query: str = Field(
        description="Natural-language or Lean signature query for Mathlib/Seele search."
    )
    top_k: int = Field(
        default=10,
        ge=1,
        le=50,
        description="Maximum number of search hits to return.",
    )


async def _handle_lean_build_check(args: LeanBuildCheckArgs) -> dict[str, Any]:
    ctx = _resolve_prover_build_context(args.file)
    if ctx is None:
        raise SystemExit(
            json.dumps(
                {
                    "status": "failed",
                    "clean": False,
                    "error_kind": "infra",
                    "error": "lean_build check has no active Seele context",
                },
                indent=2,
            )
        )

    req_path = args.file.strip().removeprefix("./")
    if not req_path or req_path == ".":
        req_path = ctx.target_file

    build_res, used_nanoda = await ctx.check_fn(req_path, args.force)
    payload = build_res.model_dump()
    payload["is_clean_kernel_proof"] = build_res.is_clean_kernel_proof
    payload["stock_compat"] = ctx.seele.effective_stock_compat
    payload["check_nanoda"] = used_nanoda
    if build_res.adapted_files:
        payload["adapted_files"] = dict(build_res.adapted_files)
    if not build_res.is_clean_kernel_proof:
        raise SystemExit(json.dumps(payload, indent=2))
    return payload


async def _handle_lean_build_search(args: LeanBuildSearchArgs) -> dict[str, Any]:
    ctx = _resolve_prover_build_context(".")
    if ctx is None:
        raise SystemExit(
            json.dumps(
                {
                    "query": args.query,
                    "hits": [],
                    "error": "lean_build search has no active Seele context",
                },
                indent=2,
            )
        )
    search_res = await ctx.seele.search(args.query, top_k=args.top_k)
    payload = search_res.model_dump()
    if search_res.error:
        raise SystemExit(json.dumps(payload, indent=2))
    return payload


LEAN_BUILD_CLI = ReflectiveTool(
    "lean_build",
    (
        "Verify Lean 4 files through MerLean's Seele + scheme_c_v3 Stock Lean v4.36.0 "
        "compatibility gate (+ nanoda kernel check on root/certificate targets) and "
        "search Mathlib declarations."
    ),
    mode="cli",
    commands=(
        ReflectiveCommand(
            "check",
            "Compile and verify a Lean 4 file with scheme_c_v3 Stock Lean (+ nanoda on root/certificate).",
            _handle_lean_build_check,
            LeanBuildCheckArgs,
        ),
        ReflectiveCommand(
            "search",
            "Search Mathlib and permitted Seele declarations with benchmark anti-copy filtering.",
            _handle_lean_build_search,
            LeanBuildSearchArgs,
        ),
    ),
)
