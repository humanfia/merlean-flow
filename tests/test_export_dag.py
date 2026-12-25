from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from tools.export_dag import export_dag


def _plan(tmp_path: Path, **overrides: Any) -> Path:
    path = tmp_path / "workspace" / ".merlean" / "plan_store.json"
    path.parent.mkdir(parents=True)
    child = {
        "id": "child",
        "lean_decl": "Submission.foo",
        "statement": "∀ (n : Nat), n = n",
        "lean_file": "Submission/Helper.lean",
        "signature_hash": None,
        "status": "FAILED",
        **overrides,
    }
    root = {
        "id": "root",
        "lean_decl": "Submission.Example.target",
        "statement": "True",
        "lean_file": "Submission.lean",
        "deps": ["child"],
    }
    data = {"schema_version": 2, "nodes": {"root": root, "child": child}}
    path.write_text(json.dumps(data), encoding="utf-8")
    return path


def test_export_cli_preserves_frozen_types_without_manufacturing_hashes(
    tmp_path: Path,
) -> None:
    plan = _plan(tmp_path)
    original = plan.read_bytes()
    output = tmp_path / "external"
    script = Path(__file__).parents[1] / "tools" / "export_dag.py"
    subprocess.run(
        [sys.executable, "-I", str(script), "--plan", plan, "--run-dir", output],
        check=True,
    )
    assert plan.read_bytes() == original
    assert list(output.iterdir()) == [output / "dag.json"]
    child, root = json.loads((output / "dag.json").read_text())["nodes"]
    assert child == {
        "id": "child",
        "lean_name": "foo",
        "lean_statement": "∀ (n : Nat), n = n",
        "module": "Submission",
        "lean_file": "Submission/Helper.lean",
        "deps": [],
    }
    assert root["deps"] == ["child"]
    assert root["lean_name"] == "Example.target"


def test_export_preserves_independent_type_locks_and_obligation_module(
    tmp_path: Path,
) -> None:
    plan = _plan(
        tmp_path,
        lean_file="Submission/Obl/Child.lean",
        signature_hash="a" * 64,
        metadata={"type_sha": "B" * 64, "irrelevant": "discard"},
    )
    child = json.loads(export_dag(plan, tmp_path / "out").read_text())["nodes"][0]
    assert child["signature_hash"] == "a" * 64
    assert child["type_sha"] == "B" * 64
    assert child["module"] == "Submission.Obl.Child"
    assert "metadata" not in child


@pytest.mark.parametrize(
    "update",
    [
        {"statement": "True\n#eval 1"},
        {"statement": "True := trivial"},
        {"lean_decl": "Submission.foo\nend"},
        {"lean_decl": "Submission.Submission.foo"},
        {"lean_file": "Submission/../Other.lean"},
        {"id": "other"},
        {"type_sha": "invalid"},
        {"type_sha": "a" * 64, "metadata": {"type_sha": "b" * 64}},
        {"deps": ["root"]},
        {"deps": ["missing"]},
    ],
)
def test_reject_invalid_export_without_writing(tmp_path: Path, update: dict) -> None:
    plan = _plan(tmp_path, **update)
    with pytest.raises(ValueError):
        export_dag(plan, tmp_path / "out")
    assert not (tmp_path / "out").exists()


def test_export_never_writes_to_workspace_or_overwrites_run(tmp_path: Path) -> None:
    plan = _plan(tmp_path)
    alias = tmp_path / "alias"
    alias.symlink_to(plan.parent.parent, target_is_directory=True)
    with pytest.raises(ValueError, match="outside"):
        export_dag(plan, alias / "out")
    assert not (alias / "out").exists()
    output = tmp_path / "external"
    dag = export_dag(plan, output)
    before = dag.read_bytes()
    with pytest.raises(FileExistsError):
        export_dag(plan, output)
    assert dag.read_bytes() == before


def test_export_refuses_duplicate_json_keys(tmp_path: Path) -> None:
    plan = _plan(tmp_path)
    plan.write_text(plan.read_text().replace('"id":', '"id":"old","id":'))
    with pytest.raises(ValueError, match="duplicate"):
        export_dag(plan, tmp_path / "out")
