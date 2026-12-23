"""Typed structured output schemas shared across MerLean 2.0 workflow roles."""

from __future__ import annotations

from typing import Literal

from pydantic import BaseModel, Field

from _core.plan_store import NodeClass
from _core.research_grade import GradeLevel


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
