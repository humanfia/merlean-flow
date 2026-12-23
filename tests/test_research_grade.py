"""Unit tests for the Schema-v2 Research Grade engine, anchor locks, and permission boundaries."""

from __future__ import annotations

import pytest

from _core.plan_store import PlanStore
from _core.research_grade import (
    AnchorMismatchError,
    GradeEngine,
    GradePermissionError,
    GradePolicyError,
)
from _seele.runtime import SeeleBuildResult, SeeleMessage, SeeleModuleResult


def _clean_build() -> SeeleBuildResult:
    return SeeleBuildResult(
        status="ok",
        modules=[SeeleModuleResult(name="MerLean.Main", state="built", messages=[])],
    )


def test_lite_cannot_record_gold_structurally() -> None:
    engine = GradeEngine()
    engine.freeze_anchor(
        decl_name="main_thm",
        lean_file="Main.lean",
        signature="theorem main_thm (n : Nat) : n + 0 = n",
    )
    engine.verify_seele_evidence(_clean_build())
    for kind in ("faithfulness_audit", "math_audit", "skeptic_audit"):
        engine.record_audit_evidence(kind=kind, passed=True, summary="ok")

    # Even with full GOLD evidence, lite is structurally forbidden from recording GOLD.
    with pytest.raises(GradePermissionError, match="lite workflow cannot record GOLD"):
        engine.record_grade(target_id="T", grade="GOLD", workflow="lite")

    # SILVER is allowed for lite.
    silver = engine.record_grade(target_id="T", grade="SILVER", workflow="lite")
    assert silver.grade == "SILVER"
    assert GradeEngine.verify_record_integrity(silver)


def test_translate_is_always_ungraded() -> None:
    engine = GradeEngine()
    engine.record_audit_evidence(kind="skeptic_audit", passed=True, summary="ok")
    with pytest.raises(GradePermissionError, match="translate workflow"):
        engine.record_grade(target_id="T", grade="BRONZE", workflow="translate")

    rec = engine.record_grade(target_id="T", grade="UNGRADED", workflow="translate")
    assert rec.grade == "UNGRADED"


def test_anchor_signature_lock_detects_drift() -> None:
    engine = GradeEngine()
    engine.freeze_anchor(
        decl_name="foo",
        lean_file="Foo.lean",
        signature="theorem foo (n : Nat) : n + 0 = n",
        conditions=["n > 0"],
    )
    # Whitespace/comment-only changes are canonicalized and accepted.
    engine.verify_anchor("foo", "theorem foo   (n : Nat) : n + 0 = n -- ok")

    # Weakening or modifying the signature raises AnchorMismatchError.
    with pytest.raises(AnchorMismatchError, match="signature drift"):
        engine.verify_anchor("foo", "theorem foo (n : Nat) : True")


def test_strict_sorry_and_non_standard_axiom_rejection() -> None:
    engine = GradeEngine(strict_axioms=True)

    sorry_build = SeeleBuildResult(
        status="ok",
        modules=[
            SeeleModuleResult(
                name="MerLean.Main",
                state="built",
                messages=[
                    SeeleMessage(
                        severity="warning",
                        file="Main.lean",
                        line=5,
                        column=2,
                        text="declaration uses 'sorry'",
                    )
                ],
            )
        ],
    )
    ev_sorry = engine.verify_seele_evidence(sorry_build)
    assert ev_sorry.passed is False
    assert "sorry" in ev_sorry.summary

    axiom_build = SeeleBuildResult(
        status="ok",
        modules=[
            SeeleModuleResult(
                name="MerLean.Main",
                state="built",
                messages=[
                    SeeleMessage(
                        severity="info",
                        file="Main.lean",
                        line=1,
                        column=1,
                        text="'main_thm' depends on axioms: [propext, Classical.choice, myCustomAxiom]",
                    )
                ],
            )
        ],
    )
    ev_ax = engine.verify_seele_evidence(axiom_build)
    assert ev_ax.passed is False
    assert "myCustomAxiom" in ev_ax.summary


def test_gold_requires_full_cone_and_all_audits_and_paper_preservation() -> None:
    store = PlanStore()
    store.add_node("L1", title="L1", statement="s1")
    store.add_node("T", title="T", statement="target", deps=["L1"])

    engine = GradeEngine()
    engine.freeze_anchor(
        decl_name="target",
        lean_file="Main.lean",
        signature="theorem target : True",
        conditions=["Hypothesis H"],
    )
    engine.verify_seele_evidence(_clean_build())
    for kind in ("faithfulness_audit", "math_audit", "skeptic_audit"):
        engine.record_audit_evidence(kind=kind, passed=True, summary="ok")

    # Cone not yet proved -> GOLD rejected
    with pytest.raises(GradePolicyError, match="dependency-cone closure"):
        engine.record_grade(
            target_id="T", grade="GOLD", workflow="heavy", plan_store=store
        )

    store.mark_proved("L1", proof_hash="h1")
    store.mark_proved("T", proof_hash="h2")
    gold = engine.record_grade(
        target_id="T", grade="GOLD", workflow="heavy", plan_store=store
    )
    assert gold.grade == "GOLD"
    assert gold.conditions == ["Hypothesis H"]
    assert GradeEngine.verify_record_integrity(gold)

    # Paper preservation: dropping declared condition is rejected
    with pytest.raises(GradePolicyError, match="declared conditions dropped"):
        GradeEngine.verify_grade_preservation(
            gold, claimed_grade="GOLD", claimed_conditions=[]
        )

    # Grade inflation is rejected
    silver_rec = gold.model_copy(update={"grade": "SILVER"})
    with pytest.raises(GradePolicyError, match="grade inflation"):
        GradeEngine.verify_grade_preservation(
            silver_rec,
            claimed_grade="GOLD",
            claimed_conditions=["Hypothesis H"],
        )
