"""Unit tests for the deterministic offline PlanStore DAG engine."""

from __future__ import annotations

from pathlib import Path

import pytest

from _core.plan_store import CycleError, NodeNotFoundError, PlanStore


def test_dag_readiness_and_dependency_cone() -> None:
    store = PlanStore(project_id="demo")
    store.add_node(
        "L1",
        title="Base lemma",
        statement="n + 0 = n",
        lean_file="A.lean",
        lean_decl="base",
    )
    store.add_node(
        "L2",
        title="Step lemma",
        statement="n + m = m + n",
        lean_file="A.lean",
        lean_decl="step",
        deps=["L1"],
    )
    store.add_node(
        "T",
        title="Main theorem",
        statement="main",
        lean_file="Main.lean",
        lean_decl="main_thm",
        node_class="TARGET",
        deps=["L2"],
    )

    assert [n.id for n in store.ready_nodes()] == ["L1"]
    assert store.dependency_cone("T") == ["L1", "L2", "T"]
    assert not store.is_cone_proved("T")

    store.mark_proved("L1", proof_hash="h1")
    assert [n.id for n in store.ready_nodes()] == ["L2"]

    store.mark_proved("L2", proof_hash="h2")
    assert [n.id for n in store.ready_nodes()] == ["T"]

    store.mark_proved("T", proof_hash="h3")
    assert store.is_cone_proved("T")


def test_cycle_detection_rejects_self_and_transitive_cycles() -> None:
    store = PlanStore()
    store.add_node("A", title="A", statement="A")
    store.add_node("B", title="B", statement="B", deps=["A"])

    with pytest.raises(CycleError):
        store.add_node("C", title="C", statement="C", deps=["C"])

    with pytest.raises(CycleError):
        store.revise_node("A", deps=["B"])


def test_revise_node_transitively_invalidates_downstream_dependents() -> None:
    store = PlanStore()
    store.add_node("N1", title="N1", statement="s1")
    store.add_node("N2", title="N2", statement="s2", deps=["N1"])
    store.add_node("N3", title="N3", statement="s3", deps=["N2"])
    store.add_node("IND", title="Independent", statement="ind")

    for nid in ("N1", "N2", "N3", "IND"):
        store.mark_proved(nid, proof_hash=f"hash-{nid}")

    invalidated = store.revise_node("N1", statement="s1_revised")
    assert invalidated == ["N2", "N3"]
    assert store.get_node("N1").version == 2
    assert store.get_node("N1").status == "READY"
    assert store.get_node("N2").status == "INVALIDATED"
    assert store.get_node("N3").status == "INVALIDATED"
    assert store.get_node("IND").status == "PROVED"
    assert not store.is_cone_proved("N3")


def test_notes_failures_two_group_search_and_disk_persistence(tmp_path: Path) -> None:
    store = PlanStore(project_id="persist-test")
    store.add_node(
        "L1",
        title="Quadratic reciprocity lemma",
        statement="legendre symbol product identity",
        lean_file="QR.lean",
        lean_decl="qr_lemma",
    )
    store.add_note(
        topic="legendre counterexample",
        content="even modulus fails legendre identity",
        kind="counterexample",
        evidence="python3 check n=2",
    )
    fail = store.mark_failed("L1", reason="type mismatch", diagnostics=["expected Nat"])
    assert fail.attempt == 1

    hits = store.search("legendre")
    assert len(hits["formal"]) == 1
    assert hits["formal"][0]["id"] == "L1"
    assert len(hits["informal"]) == 1
    assert hits["informal"][0]["kind"] == "counterexample"

    save_path = tmp_path / "plan.json"
    store.save_to_path(save_path)
    reloaded = PlanStore.load_from_path(save_path)
    assert reloaded.project_id == "persist-test"
    assert reloaded.get_node("L1").status == "FAILED"
    assert len(reloaded.failures) == 1
    assert len(reloaded.notes) == 1

    with pytest.raises(NodeNotFoundError):
        reloaded.get_node("MISSING")
