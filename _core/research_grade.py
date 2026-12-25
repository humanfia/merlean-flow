"""Schema-v2 Research Grade engine (BRONZE / SILVER / GOLD) with anchor locks and Seele verification."""

from __future__ import annotations

import datetime
import hashlib
import json
import re
from typing import Literal

from hmz.flows import EnvFileNotFound, FilesEnvMixin
from pydantic import BaseModel, Field

from _core.plan_store import PlanStore
from _seele.runtime import SeeleBuildResult

GradeLevel = Literal["UNGRADED", "BRONZE", "SILVER", "GOLD"]
WorkflowKind = Literal[
    "lite", "heavy", "prove", "formalize", "translate", "paper_writing"
]
EvidenceKind = Literal[
    "seele_build",
    "skeptic_audit",
    "faithfulness_audit",
    "math_audit",
    "decomposition_audit",
    "computation",
]

_GRADE_RANK: dict[GradeLevel, int] = {
    "UNGRADED": 0,
    "BRONZE": 1,
    "SILVER": 2,
    "GOLD": 3,
}

_REQUIRED_GOLD_AUDITS: frozenset[EvidenceKind] = frozenset(
    {"faithfulness_audit", "math_audit", "skeptic_audit"}
)


class GradeError(Exception):
    """Base error for research grade operations."""


class GradePermissionError(GradeError):
    """Raised when a workflow attempts to record a grade above its structural ceiling."""


class GradePolicyError(GradeError):
    """Raised when evidence, axiom, or audit requirements for a grade are not met."""


class AnchorMismatchError(GradeError):
    """Raised when a frozen theorem signature has been modified or weakened."""


def _utc_now() -> str:
    return datetime.datetime.now(datetime.UTC).isoformat()


def normalize_signature(signature: str) -> str:
    """Canonicalize whitespace and comments in a Lean theorem signature for hashing."""
    without_line_comments = re.sub(r"--[^\n]*", "", signature)
    collapsed = re.sub(r"\s+", " ", without_line_comments).strip()
    return collapsed


def signature_digest(signature: str) -> str:
    normalized = normalize_signature(signature)
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def _canonical_hash(payload: object) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


class TheoremAnchor(BaseModel):
    """Immutable theorem-face lock preventing silent statement weakening."""

    decl_name: str
    lean_file: str
    signature: str
    signature_hash: str
    conditions: list[str] = Field(default_factory=list)
    frozen_at: str = Field(default_factory=_utc_now)


class EvidenceRecord(BaseModel):
    """Hashed evidence entry backing a research grade."""

    kind: EvidenceKind
    digest: str
    summary: str
    passed: bool
    recorded_at: str = Field(default_factory=_utc_now)


class GradeRecord(BaseModel):
    """Schema-v2 tamper-evident research grade record."""

    schema_version: int = 2
    target_id: str
    grade: GradeLevel
    workflow: WorkflowKind
    anchors: dict[str, TheoremAnchor] = Field(default_factory=dict)
    conditions: list[str] = Field(default_factory=list)
    evidence: list[EvidenceRecord] = Field(default_factory=list)
    recorded_at: str = Field(default_factory=_utc_now)
    record_hash: str = ""

    def compute_hash(self) -> str:
        payload = {
            "schema_version": self.schema_version,
            "target_id": self.target_id,
            "grade": self.grade,
            "workflow": self.workflow,
            "anchors": {
                k: {
                    "decl_name": v.decl_name,
                    "lean_file": v.lean_file,
                    "signature_hash": v.signature_hash,
                    "conditions": sorted(v.conditions),
                }
                for k, v in sorted(self.anchors.items())
            },
            "conditions": sorted(self.conditions),
            "evidence": [
                {
                    "kind": e.kind,
                    "digest": e.digest,
                    "passed": e.passed,
                }
                for e in self.evidence
            ],
        }
        return _canonical_hash(payload)


class GradeEngine:
    """Enforces MerLean 2.0 grade invariants, anchor locks, and Seele axiom policy."""

    def __init__(self, *, strict_axioms: bool = True) -> None:
        self.strict_axioms = strict_axioms
        self._anchors: dict[str, TheoremAnchor] = {}
        self._evidence: list[EvidenceRecord] = []

    @property
    def anchors(self) -> dict[str, TheoremAnchor]:
        return dict(self._anchors)

    @property
    def evidence(self) -> list[EvidenceRecord]:
        return list(self._evidence)

    def freeze_anchor(
        self,
        *,
        decl_name: str,
        lean_file: str,
        signature: str,
        conditions: list[str] | None = None,
    ) -> TheoremAnchor:
        """Freeze a theorem's canonical signature; subsequent changes fail verification."""
        anchor = TheoremAnchor(
            decl_name=decl_name,
            lean_file=lean_file,
            signature=normalize_signature(signature),
            signature_hash=signature_digest(signature),
            conditions=list(dict.fromkeys(conditions or [])),
        )
        if decl_name in self._anchors:
            existing = self._anchors[decl_name]
            if existing.signature_hash != anchor.signature_hash:
                raise AnchorMismatchError(
                    f"anchor {decl_name!r} is already frozen with hash "
                    f"{existing.signature_hash[:12]}; refusing re-freeze with "
                    f"{anchor.signature_hash[:12]}"
                )
            return existing
        self._anchors[decl_name] = anchor
        return anchor

    def verify_anchor(self, decl_name: str, current_signature: str) -> None:
        """Verify that ``current_signature`` matches the frozen anchor."""
        anchor = self._anchors.get(decl_name)
        if anchor is None:
            raise AnchorMismatchError(f"no frozen anchor for {decl_name!r}")
        current_hash = signature_digest(current_signature)
        if current_hash != anchor.signature_hash:
            raise AnchorMismatchError(
                f"theorem signature drift detected for {decl_name!r}: "
                f"expected {anchor.signature_hash[:12]}, got {current_hash[:12]}"
            )

    def verify_seele_evidence(
        self,
        build_result: SeeleBuildResult,
        *,
        allow_sorry: bool = False,
        summary: str | None = None,
    ) -> EvidenceRecord:
        """Validate a Seele build result against strict sorry/axiom policy and bank hashed evidence."""
        passed = True
        reasons: list[str] = []

        if build_result.status != "ok":
            passed = False
            reasons.append(build_result.error or "seele build status != ok")
        elif not build_result.has_valid_verdict:
            passed = False
            reasons.append("incomplete or contradictory Seele result")
        if build_result.has_infra_fault:
            passed = False
            reasons.append("seele build reported infra fault")
        if build_result.error_messages:
            passed = False
            reasons.append(f"{len(build_result.error_messages)} error diagnostic(s)")
        if not allow_sorry and build_result.has_sorry_or_admit:
            passed = False
            reasons.append("proof contains sorry/admit")
        if self.strict_axioms and build_result.non_standard_axioms:
            passed = False
            reasons.append(
                f"non-standard axioms detected: {', '.join(build_result.non_standard_axioms)}"
            )

        digest = _canonical_hash(build_result.model_dump())
        text = summary or ("clean Seele kernel build" if passed else "; ".join(reasons))
        record = EvidenceRecord(
            kind="seele_build",
            digest=digest,
            summary=text,
            passed=passed,
        )
        self._evidence.append(record)
        return record

    def record_audit_evidence(
        self,
        *,
        kind: EvidenceKind,
        passed: bool,
        summary: str,
        payload: object | None = None,
    ) -> EvidenceRecord:
        """Bank a hashed audit or computation evidence record."""
        digest = _canonical_hash(
            {"kind": kind, "passed": passed, "summary": summary, "payload": payload}
        )
        record = EvidenceRecord(
            kind=kind,
            digest=digest,
            summary=summary,
            passed=passed,
        )
        self._evidence.append(record)
        return record

    def record_grade(
        self,
        *,
        target_id: str,
        grade: GradeLevel,
        workflow: WorkflowKind,
        conditions: list[str] | None = None,
        plan_store: PlanStore | None = None,
    ) -> GradeRecord:
        """Validate all workflow permission & evidence gates and emit a hashed ``GradeRecord``."""
        # Structural permission boundary: lite can NEVER record GOLD.
        if workflow == "lite" and grade == "GOLD":
            raise GradePermissionError(
                "lite workflow cannot record GOLD grade; maximum allowed grade is SILVER"
            )

        # Structural boundary: translate is statement-only and explicitly unproved.
        if workflow == "translate" and grade != "UNGRADED":
            raise GradePermissionError(
                "translate workflow is statement-only and cannot award a research grade"
            )

        if grade == "BRONZE":
            self._require_passing("skeptic_audit", grade)

        elif grade == "SILVER":
            self._require_passing("skeptic_audit", grade)
            self._require_passing("seele_build", grade)

        elif grade == "GOLD":
            if workflow not in ("heavy", "formalize", "prove"):
                raise GradePermissionError(
                    f"workflow {workflow!r} is not permitted to record GOLD"
                )
            self._require_passing("seele_build", grade)
            for req in sorted(_REQUIRED_GOLD_AUDITS):
                self._require_passing(req, grade)
            if not self._anchors:
                raise GradePolicyError(
                    "GOLD grade requires at least one frozen theorem anchor"
                )
            if plan_store is not None and not plan_store.is_cone_proved(target_id):
                raise GradePolicyError(
                    f"GOLD grade requires full dependency-cone closure for {target_id!r}"
                )

        merged_conditions = list(
            dict.fromkeys(
                [
                    *(conditions or []),
                    *(
                        cond
                        for anchor in self._anchors.values()
                        for cond in anchor.conditions
                    ),
                ]
            )
        )
        record = GradeRecord(
            target_id=target_id,
            grade=grade,
            workflow=workflow,
            anchors=dict(self._anchors),
            conditions=merged_conditions,
            evidence=list(self._evidence),
        )
        record.record_hash = record.compute_hash()
        return record

    def has_passing_evidence(self, kind: EvidenceKind) -> bool:
        """Use the same evidence test for grade selection and strict validation."""
        return any(e.kind == kind and e.passed for e in self._evidence)

    def _require_passing(self, kind: EvidenceKind, grade: GradeLevel) -> None:
        if not self.has_passing_evidence(kind):
            raise GradePolicyError(
                f"{grade} grade requires at least one passing {kind!r} evidence record"
            )

    @staticmethod
    def verify_record_integrity(record: GradeRecord) -> bool:
        return record.record_hash == record.compute_hash()

    @staticmethod
    def verify_grade_preservation(
        record: GradeRecord,
        *,
        claimed_grade: GradeLevel,
        claimed_conditions: list[str],
    ) -> None:
        """Ensure paper writing never inflates a grade or drops declared conditions."""
        if _GRADE_RANK[claimed_grade] > _GRADE_RANK[record.grade]:
            raise GradePolicyError(
                f"grade inflation rejected: recorded {record.grade}, claimed {claimed_grade}"
            )
        missing = sorted(set(record.conditions) - set(claimed_conditions))
        if missing:
            raise GradePolicyError(
                f"declared conditions dropped from manuscript: {', '.join(missing)}"
            )

    @staticmethod
    async def save_record_to_env(
        env: FilesEnvMixin, path: str, record: GradeRecord
    ) -> None:
        await env.write(path, record.model_dump_json(indent=2).encode("utf-8"))

    @staticmethod
    async def load_record_from_env(env: FilesEnvMixin, path: str) -> GradeRecord | None:
        try:
            raw = await env.read(path)
        except EnvFileNotFound:
            return None
        return GradeRecord.model_validate_json(raw.decode("utf-8"))
