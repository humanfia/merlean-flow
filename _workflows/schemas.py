"""Typed structured output schemas shared across MerLean 2.0 workflow roles."""

from __future__ import annotations

import contextlib
import json
import re
from typing import Any, Literal

from hmz.flows import Agent, OutputSchemaError
from pydantic import BaseModel, Field, ValidationError

from _core.plan_store import NodeClass
from _core.research_grade import GradeLevel

_FENCED_JSON_RE = re.compile(r"```(?:json|JSON)?\s*\n?(.*?)```", re.DOTALL)


def extract_structured_output[TOutput: BaseModel](
    raw: str,
    schema: type[TOutput],
) -> TOutput | None:
    """Extract a validated ``schema`` instance from raw, fenced, or concatenated JSON text."""
    text = raw.strip()
    if not text:
        return None
    try:
        return schema.model_validate_json(text)
    except (ValidationError, ValueError):
        pass

    segments = [
        m.group(1).strip() for m in _FENCED_JSON_RE.finditer(text) if m.group(1).strip()
    ]
    segments.append(text)

    decoder = json.JSONDecoder()
    for segment in segments:
        try:
            return schema.model_validate_json(segment)
        except (ValidationError, ValueError):
            pass

        matches: list[TOutput] = []
        idx = 0
        n = len(segment)
        while idx < n:
            brace = segment.find("{", idx)
            if brace < 0:
                break
            try:
                obj, end = decoder.raw_decode(segment, brace)
            except json.JSONDecodeError:
                idx = brace + 1
                continue
            if isinstance(obj, dict):
                try:
                    matches.append(schema.model_validate(obj))
                    idx = max(end, brace + 1)
                    continue
                except ValidationError:
                    pass
            idx = brace + 1
        if matches:
            return matches[-1]
    return None


def recover_structured_from_error[TOutput: BaseModel](
    exc: BaseException,
    schema: type[TOutput],
) -> TOutput | None:
    """Recover a valid ``schema`` object from ``OutputSchemaError`` cause inputs or message."""
    candidates: list[str] = []
    seen: set[int] = set()
    curr: BaseException | None = exc
    while curr is not None and id(curr) not in seen and len(seen) < 8:
        seen.add(id(curr))
        errors_fn = getattr(curr, "errors", None)
        if callable(errors_fn):
            with contextlib.suppress(Exception):
                for item in errors_fn():
                    if not isinstance(item, dict):
                        continue
                    inp = item.get("input")
                    if isinstance(inp, bytes):
                        candidates.append(inp.decode("utf-8", errors="replace"))
                    elif isinstance(inp, str):
                        candidates.append(inp)
        msg = str(curr)
        if ': "' in msg:
            quoted = msg[msg.index(': "') + 2 :].strip()
            try:
                unescaped = json.loads(quoted)
                if isinstance(unescaped, str):
                    candidates.append(unescaped)
            except json.JSONDecodeError:
                pass
        if msg:
            candidates.append(msg)
        curr = curr.__cause__ or curr.__context__

    for candidate in candidates:
        parsed = extract_structured_output(candidate, schema)
        if parsed is not None:
            return parsed
    return None


async def run_structured[TOutput: BaseModel](
    agent: Agent,
    prompt: str,
    *,
    session: Any,
    output_schema: type[TOutput],
    env: Any = None,
    max_retries: int = 1,
) -> TOutput:
    """Run ``agent`` with ``output_schema``, recovering concatenated/fenced JSON or retrying once."""
    try:
        return await agent.run(
            prompt,
            session=session,
            env=env,
            output_schema=output_schema,
        )
    except OutputSchemaError as exc:
        recovered = recover_structured_from_error(exc, output_schema)
        if recovered is not None:
            return recovered
        last_exc: OutputSchemaError = exc

    for _ in range(max(0, max_retries)):
        retry_prompt = (
            f"Your previous response could not be parsed as {output_schema.__name__}. "
            "Reply with ONLY a single valid JSON object (no markdown fences, no commentary, "
            "and do not repeat the JSON object) matching this JSON Schema:\n\n"
            f"{json.dumps(output_schema.model_json_schema())}"
        )
        raw_reply = await agent.run(
            retry_prompt,
            session=session,
            env=env,
        )
        recovered = extract_structured_output(raw_reply, output_schema)
        if recovered is not None:
            return recovered
    raise last_exc


class RoutePitch(BaseModel):
    """Structured pitch returned by a route-scout agent."""

    route: str
    angle: str
    representation: str
    skeleton: list[str] = Field(default_factory=list)
    weakest_step: str = ""
    kill_test: str = ""
    viability: Literal["strong", "plausible", "speculative", "dead-angle"] = "plausible"


class AuditVerdict(BaseModel):
    """Structured verdict returned by a cold-start read-only auditor/skeptic."""

    lens: str = "full"
    passed: bool
    objections: list[str] = Field(default_factory=list)
    summary: str = ""
    conditions_detected: list[str] = Field(default_factory=list)


class PlanNodeSpec(BaseModel):
    """A single node proposed during formalization or route decomposition."""

    id: str
    title: str
    statement: str
    lean_file: str
    lean_decl: str
    node_class: NodeClass = "NOVEL"
    deps: list[str] = Field(default_factory=list)


class FormalizationSpec(BaseModel):
    """Structured Phase-A formalization output freezing target anchors and DAG nodes."""

    target_id: str
    target_decl: str
    target_file: str
    target_signature: str
    conditions: list[str] = Field(default_factory=list)
    nodes: list[PlanNodeSpec] = Field(default_factory=list)


class CompileFixReport(BaseModel):
    """Structured summary returned by a prover after a compile-fix attempt."""

    file: str
    decl: str
    result: Literal["clean", "needs_update", "stuck", "infra_failure"] = "clean"
    summary: str = ""
    signature: str = ""


class ExploreReport(BaseModel):
    """Structured findings returned by a read-only explore scout."""

    topic: str
    answer: str
    confidence: Literal["high", "medium", "low"] = "medium"
    evidence: list[str] = Field(default_factory=list)
    caveats: list[str] = Field(default_factory=list)


class PaperDraft(BaseModel):
    """Structured manuscript output returned by the isolated paper-writing role."""

    title: str
    claimed_grade: GradeLevel
    claimed_conditions: list[str] = Field(default_factory=list)
    content: str
    changes_summary: str = ""


class PaperAuditReport(BaseModel):
    """Structured read-only audit result for a manuscript."""

    passed: bool
    claimed_grade: GradeLevel
    claimed_conditions: list[str] = Field(default_factory=list)
    issues: list[str] = Field(default_factory=list)
    summary: str = ""
