"""Offline checks for the official checker wrapper. No compiler or service is used."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from tools import check_ds as gate


def _receipt(node: str = "root") -> str:
    mode = "official kind=root" if node == "root" else "node kind=single"
    intro = (
        "[check] official: cold (no seed)"
        if node == "root"
        else f"[check] node {node}: entry"
    )
    return (
        f"{intro}\n"
        f"[check] summary: checker=check-v20 check_sh={gate.CHECK[:12]} "
        f"manifest={gate.MANIFEST[:12]} path={mode} seed=none ledger=skipped stopped_at=none\n"
        f"[check] lean4export: the pinned one ({gate.EXPORT[:16]})\n"
        "[check] comparator pinned\n"
        "nanoda kernel accepts the solution\n"
        "Lean default kernel accepts the solution\n"
        "Your solution is okay!\n"
    )


@pytest.mark.parametrize(
    "marker",
    [
        "seed=none",
        "ledger=skipped",
        "path=official",
        "official: cold",
        "kind=root",
        "check_sh=",
        "manifest=",
        "lean4export:",
        "nanoda",
        "Lean default",
        "Your solution",
    ],
)
def test_missing_verifier_evidence_fails(marker: str) -> None:
    assert not gate._accepted(_receipt().replace(marker, "changed"), "root")


def test_wrong_mode_duplicate_or_spoofed_success() -> None:
    assert not gate._accepted(_receipt("child"), "root")
    assert not gate._accepted(_receipt(), "child")
    assert not gate._accepted(_receipt() + "Your solution is okay!\n", "root")
    assert not gate._accepted(_receipt() + "[check] ERROR: reject\n", "root")
    assert not gate._accepted("[check] comparator spoof\n" + _receipt(), "root")


@pytest.fixture
def dirs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> tuple[Path, Path]:
    tmp_path = tmp_path.resolve()
    trusted = tmp_path / "trusted"
    workspace = tmp_path / "candidate"
    trusted.mkdir()
    workspace.mkdir()
    (workspace / "Solution.lean").write_text("import Submission")
    (workspace / "Submission.lean").write_text("import Mathlib")
    digest = gate._sha(workspace / "Solution.lean")
    (trusted / "protected.sha256").write_text(f"{digest}  Solution.lean\n")
    monkeypatch.setattr(
        gate, "_checker", lambda _: lambda text: [text.split()[-1].split(".")]
    )
    executable = tmp_path / "test-tool"
    executable.write_text("mock")
    monkeypatch.setattr(gate.shutil, "which", lambda name, *, path: str(executable))
    monkeypatch.setattr(gate, "EXPORT", gate._sha(executable))
    return workspace, trusted


def test_root_is_cold_and_fails_on_nonzero(
    dirs: tuple[Path, Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    workspace, trusted = dirs
    for key in (
        "LOT_ROOT_FAST",
        "LOT_BUILD_SEED",
        "COMPARATOR_BIN",
        "BASH_ENV",
        "HUMANIZE_RUN_DIR",
    ):
        monkeypatch.setenv(key, "1")

    def checker(cmd, *, cwd, env, **kwargs):
        assert cmd == ["/bin/bash", str(trusted / "check.sh"), "root"]
        assert cwd == workspace
        assert str(Path.home() / ".elan/bin") in env["PATH"].split(os.pathsep)
        assert not (
            env.keys()
            & {
                "LOT_ROOT_FAST",
                "LOT_BUILD_SEED",
                "COMPARATOR_BIN",
                "BASH_ENV",
                "HUMANIZE_RUN_DIR",
            }
        )
        return subprocess.CompletedProcess(cmd, rc, _receipt())

    monkeypatch.setattr(gate.subprocess, "run", checker)
    rc = 0
    assert gate.check_ds(workspace=workspace, trusted=trusted)
    rc = 1
    with pytest.raises(ValueError, match="exit 1"):
        gate.check_ds(workspace=workspace, trusted=trusted)


def test_child_dag_pin_and_snapshot(
    dirs: tuple[Path, Path], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    workspace, trusted = dirs
    run = tmp_path.resolve() / "run"
    run.mkdir()
    dag = run / "dag.json"
    dag.write_text('{"nodes":[{"id":"leaf"}]}')
    digest = gate._sha(dag)
    args = dict(workspace=workspace, trusted=trusted, run_dir=run, node="leaf")

    def checker(cmd, *, env, **kwargs):
        assert cmd[-1] == "leaf" and env["HUMANIZE_RUN_DIR"] == str(run)
        if mutate:
            dag.write_text("{}")
        return subprocess.CompletedProcess(cmd, 0, _receipt("leaf"))

    monkeypatch.setattr(gate.subprocess, "run", checker)
    mutate = False
    assert gate.check_ds(**args, dag_sha256=digest)
    with pytest.raises(ValueError, match="digest mismatch"):
        gate.check_ds(**args, dag_sha256="0" * 64)
    mutate = True
    with pytest.raises(ValueError, match="changed"):
        gate.check_ds(**args, dag_sha256=digest)


def test_import_hygiene_symlinks_and_protected_files(dirs: tuple[Path, Path]) -> None:
    workspace, trusted = dirs
    helpers = workspace / "Submission"
    helpers.mkdir()
    leaf = helpers / "Leaf.lean"
    leaf.write_text("import LeanPool.Foo")
    with pytest.raises(ValueError, match="LeanPool"):
        gate.check_ds(workspace=workspace, trusted=trusted)
    leaf.unlink()
    leaf.symlink_to(workspace / "Submission.lean")
    with pytest.raises(ValueError, match="symlink"):
        gate.check_ds(workspace=workspace, trusted=trusted)
    (workspace / "Solution.lean").write_text("import Other")
    with pytest.raises(ValueError, match="digest mismatch"):
        gate.check_ds(workspace=workspace, trusted=trusted)


def test_reject_untrusted_checker_before_execution(tmp_path: Path) -> None:
    (tmp_path / "check.sh").write_text("exit 0")
    with pytest.raises(ValueError, match="pinned"):
        gate._checker(tmp_path)


def test_child_auto_import_before_lotcheck(dirs, tmp_path, monkeypatch):
    import json

    from _workflows.submission import ds_type_sha, imports

    workspace, trusted = dirs
    monkeypatch.setattr(
        gate, "_checker", lambda _: lambda s: [m.split(".") for m in imports(s)]
    )
    (workspace / "Submission").mkdir()
    (workspace / "Submission/Leaf.lean").write_text("theorem leaf : True := trivial")
    run = tmp_path / "run"
    run.mkdir()
    entry = dict(
        id="leaf",
        module="Submission",
        lean_statement="True",
        type_sha=ds_type_sha("True"),
        lean_file="Submission/Leaf.lean",
    )
    dag = run / "dag.json"
    dag.write_text(json.dumps(dict(nodes=[entry])))

    def checker(cmd, **kwargs):
        assert (
            workspace / "Submission.lean"
        ).read_text() == "import Submission.Leaf\nimport Mathlib"
        return subprocess.CompletedProcess(cmd, 0, _receipt("leaf"))

    monkeypatch.setattr(gate.subprocess, "run", checker)
    for _ in range(2):
        assert gate.check_ds(
            trusted=trusted, workspace=workspace, node="leaf", run_dir=run
        )
    entry["lean_statement"] = "False"
    dag.write_text(json.dumps(dict(nodes=[entry])))
    with pytest.raises(ValueError, match="type_sha"):
        gate.check_ds(trusted=trusted, workspace=workspace, node="leaf", run_dir=run)
