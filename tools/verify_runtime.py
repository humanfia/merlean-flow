"""Offline preflight for the installed DS service and client.

Run with the release's .venv/bin first on PATH and its Python interpreter.
Do not reinstall the archived Seele wheel or put loose seele/src on PYTHONPATH.
The manifest pins the patched *installed* implementation separately.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import shutil
import ssl
import sys
import sysconfig
import zipfile
from pathlib import Path

RELEASE = "seele-v3-memguard-20261224"
HMZPROVER = "aff58fd26fd4d856be8c7928f85295285bb7ddf8"
SEELE = "b2599e95091001a11de1f144f1176d024b0c8632"
MANIFEST_SHA = "dc403d84c9871200586849926d61fe930a57e10f8c1bccb59a5d572e18641ea1"
ENTRYPOINTS = {
    "hmz": "3cf814cc65758d577a6d5f832e552e4e8cd926afe8c7179a19c33bcbae1a2c5a",
    "hmzprover": "ff57ca533151cd7e4837f02fe0dc909c179b2cc64bc1a553e2aa7086813b63da",
    "seele": "8c6cac155f6b435ca3d18e42f6ccca72d8d0f3858b028b94e6c9cef473b07bff",
}
SERVICE = {
    "ops/seele_supervisor.py": "3b9f9d686d0e58f1cc4c4137b3f28ef5352fcfc8e05e9fe794afb86e45c083ee",
    "ops/seele_memory.py": "6e457693bbefe286b415d750398836c760cf9d6a432f81bcdcc6d501427b437d",
    "ops/seele_offline_boot.py": "37b8fb6cb321838cedb13a403f788cf99a5a8f006b9cd8964c821aa0d389e419",
    "slurm/seele-service.sbatch": "6be17d52c9774e02b07a2ea3f23e6523985e749fc8e1c231ee317efb84abffba",
}


def _check(base: Path, name: str, expected: str) -> None:
    path = base / name
    if not path.is_file() or path.resolve() != path:
        raise ValueError(f"missing or redirected file {name}")
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"digest mismatch for {name}")


def _environment(root: Path) -> Path:
    venv = root / ".venv"
    if (
        Path(sys.prefix).resolve() != venv
        or sys.version_info[:2] != (3, 13)
        or not ssl.HAS_PSK
        or not ssl.HAS_TLSv1_3
    ):
        raise ValueError("use the release Python 3.13 with TLS PSK and TLS 1.3")
    site = Path(sysconfig.get_path("purelib")).resolve()
    if not site.is_relative_to(venv):
        raise ValueError("external site-packages")
    for name, digest in ENTRYPOINTS.items():
        binary = shutil.which(name)
        if not binary or Path(binary).resolve() != venv / "bin" / name:
            raise ValueError(f"wrong {name} on PATH")
        _check(venv / "bin", name, digest)
        spec = importlib.util.find_spec(name)
        allowed = {site / name / "__init__.py"}
        # The service launcher also prepends its own hmzprover checkout.
        if name == "hmzprover":
            allowed.add(root / name / name / "__init__.py")
        if not spec or not spec.origin or Path(spec.origin).resolve() not in allowed:
            raise ValueError(f"unexpected {name} import origin")
    return site


def verify(root: Path) -> dict[str, str | int]:
    root = root.resolve()
    manifest = "MEMGUARD_MANIFEST.json"
    _check(root, manifest, MANIFEST_SHA)
    data = json.loads((root / manifest).read_bytes())
    if (
        data["release"] != RELEASE
        or data["hmzprover_commit"] != HMZPROVER
        or data["seele_commit"] != SEELE
        or len(data["seele_files_sha256"]) != data["seele_files_count"]
    ):
        raise ValueError("unexpected release pins or file count")
    site = _environment(root)
    for name, digest in SERVICE.items():
        _check(root / "hmzprover" / "deploy", name, digest)
    for name, digest in data["seele_files_sha256"].items():
        _check(site / "seele", name, digest)

    # Only hmz and hmzprover match their archived wheels. Seele's memory
    # and importer fixes are installed overlays pinned by the hashes above.
    counts: dict[str, int] = {}
    for name, digest in data["wheels"].items():
        _check(root / "wheels", name, digest)
        package = name.split("-", 1)[0]
        if package not in {"hmz", "hmzprover"}:
            continue
        count = 0
        with zipfile.ZipFile(root / "wheels" / name) as wheel:
            for member in wheel.namelist():
                if not member.startswith(package + "/") or member.endswith("/"):
                    continue
                expected = hashlib.sha256(wheel.read(member)).hexdigest()
                _check(site, member, expected)
                if package == "hmzprover":
                    _check(root / "hmzprover", member, expected)
                count += 1
        counts[package + "_files"] = count
    return {
        "release": RELEASE,
        "hmzprover_commit": HMZPROVER,
        "seele_commit": SEELE,
        "seele_files": data["seele_files_count"],
        "wheels": len(data["wheels"]),
        **counts,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path)
    try:
        print(json.dumps(verify(parser.parse_args().release), sort_keys=True))
    except ValueError as exc:
        sys.exit(f"runtime check failed, {exc}")
    except (OSError, ImportError, zipfile.BadZipFile) as exc:
        sys.exit(f"runtime check failed, {type(exc).__name__}")
