"""Exercise runtime preflight with tiny local fixtures and no live services."""

from __future__ import annotations

import hashlib
import json
import zipfile
from pathlib import Path
from types import SimpleNamespace

import pytest

from tools import verify_runtime as pins


def _write(path: Path, content: bytes) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content)
    return hashlib.sha256(content).hexdigest()


@pytest.fixture
def runtime(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    tmp_path = tmp_path.resolve()
    venv = tmp_path / ".venv"
    site = venv / "site"
    monkeypatch.setattr(
        pins, "sys", SimpleNamespace(prefix=str(venv), version_info=(3, 13))
    )
    monkeypatch.setattr(pins, "ssl", SimpleNamespace(HAS_PSK=True, HAS_TLSv1_3=True))
    monkeypatch.setattr(pins.sysconfig, "get_path", lambda _: str(site))
    monkeypatch.setattr(pins.shutil, "which", lambda name: str(venv / "bin" / name))
    monkeypatch.setattr(
        pins.importlib.util,
        "find_spec",
        lambda name: SimpleNamespace(origin=str(site / name / "__init__.py")),
    )
    monkeypatch.setattr(
        pins,
        "ENTRYPOINTS",
        {name: _write(venv / "bin" / name, b"cli") for name in pins.ENTRYPOINTS},
    )
    service = "ops/seele_supervisor.py"
    monkeypatch.setattr(
        pins,
        "SERVICE",
        {service: _write(tmp_path / "hmzprover/deploy" / service, b"guard")},
    )
    wheel_dir = tmp_path / "wheels"
    wheel_dir.mkdir()
    wheels = {}
    for name in pins.ENTRYPOINTS:
        member = f"{name}/__init__.py"
        wheel_path = wheel_dir / f"{name}-fixture.whl"
        with zipfile.ZipFile(wheel_path, "w") as wheel:
            wheel.writestr(member, b"archived")
        wheels[wheel_path.name] = hashlib.sha256(wheel_path.read_bytes()).hexdigest()
        if name == "hmzprover":
            _write(tmp_path / name / member, b"archived")
        _write(site / member, b"archived")
    digest = _write(site / "seele/__init__.py", b"patched")
    manifest = {
        "release": pins.RELEASE,
        "hmzprover_commit": pins.HMZPROVER,
        "seele_commit": pins.SEELE,
        "seele_files_sha256": {"__init__.py": digest},
        "seele_files_count": 1,
        "wheels": wheels,
    }
    sha = _write(tmp_path / "MEMGUARD_MANIFEST.json", json.dumps(manifest).encode())
    monkeypatch.setattr(pins, "MANIFEST_SHA", sha)
    return tmp_path


def test_installed_overlay_required(runtime: Path) -> None:
    assert pins.verify(runtime)["hmzprover_files"] == 1
    _write(runtime / ".venv/site/seele/__init__.py", b"archived")
    with pytest.raises(ValueError, match="digest mismatch"):
        pins.verify(runtime)


@pytest.mark.parametrize(
    "file",
    [
        "MEMGUARD_MANIFEST.json",
        ".venv/bin/seele",
        ".venv/site/hmz/__init__.py",
        "hmzprover/hmzprover/__init__.py",
        "hmzprover/deploy/ops/seele_supervisor.py",
        "wheels/seele-fixture.whl",
    ],
)
def test_runtime_rejects_tampering(runtime: Path, file: str) -> None:
    _write(runtime / file, b"changed")
    with pytest.raises(ValueError, match="digest mismatch"):
        pins.verify(runtime)


def test_runtime_rejects_shadowed_import(
    runtime: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(
        pins.importlib.util,
        "find_spec",
        lambda name: SimpleNamespace(origin=str(runtime / name / "__init__.py")),
    )
    with pytest.raises(ValueError, match="import origin"):
        pins.verify(runtime)


def test_runtime_rejects_shadowed_cli(
    runtime: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(pins.shutil, "which", lambda name: str(runtime / name))
    with pytest.raises(ValueError, match="on PATH"):
        pins.verify(runtime)


def test_runtime_rejects_unpinned_revision(
    runtime: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(pins, "SEELE", "different")
    with pytest.raises(ValueError, match="release pins"):
        pins.verify(runtime)
