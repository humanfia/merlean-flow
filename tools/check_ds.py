"""Run the pinned direct_summand v20 checker on a quiescent workspace.

Use python3 -I tools/check_ds.py --trusted ABS_DIR --workspace DIR.
For a child, add --node ID --run-dir EXTERNAL_DIR and optionally
--dag-sha256 SHA256 from a trusted freeze of the exported dag.json.
A child check may add its missing import in Submission.lean before the check.
This deliverable additionally excludes LeanPool imports in Submission.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path

CHECK = "25a6bd80be3a821915cfaa704ea1de5200946d30c6f8110d9c8ae59f8259f153"
MANIFEST = "7dac8a3b1f0669ccf66bbae29011c1a367823a6b2a3dec81093a2029f15e28d3"
EXPORT = "c265fa43d739374740730c90b7996ef7418e4fec1296c818c8d671e184b39766"
Imports = Callable[[str], list[list[str]] | None]


def _sha(path: Path) -> str:
    if path.is_symlink() or not path.is_file():
        raise ValueError("missing or redirected verifier input")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _verify_list(base: Path, manifest: Path) -> None:
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ")
        if _sha(base / name) != digest:
            raise ValueError(f"digest mismatch for {name}")


def _checker(trusted: Path) -> Imports:
    manifest = trusted / "MANIFEST.sha256"
    if _sha(trusted / "check.sh") != CHECK or _sha(manifest) != MANIFEST:
        raise ValueError("expected the pinned direct_summand v20-nofloor checker")
    _verify_list(trusted, manifest)
    # Use the verified checker's Lean parser, including quoted module names.
    return runpy.run_path(str(trusted / "lotcheck.py"))["lean_imports"]


def _candidate(workspace: Path, trusted: Path, imports: Imports) -> dict[Path, str]:
    _verify_list(workspace, trusted / "protected.sha256")
    files = [workspace / "Submission.lean"]
    directories = [workspace / "Submission"]
    while directories:
        directory = directories.pop()
        if directory.is_symlink():
            raise ValueError("symlink in Submission")
        if directory.exists():
            for path in directory.iterdir():
                if path.is_symlink():
                    raise ValueError("symlink in Submission")
                (directories if path.is_dir() else files).append(path)
    snapshot = {}
    for path in files:
        snapshot[path] = _sha(path)
        modules = imports(path.read_text(encoding="utf-8-sig"))
        if modules is None or any(parts[0] == "LeanPool" for parts in modules):
            raise ValueError("ambiguous header or LeanPool import in Submission")
    return snapshot


def _environment() -> dict[str, str]:
    home = Path.home()
    elan = home / ".elan"
    tools = home / "lot-prov/lean-tools/v4360"
    # env.sh prepends its own three search directories. Include those first
    # here as well so preflight resolves precisely what the checker will use.
    dirs = [
        elan / "bin",
        home / "lean-tools/v4360/lean4export/.lake/build/bin",
        home / "lean-tools/v4360/bin",
        elan / "toolchains/leanprover--lean4---v4.36.0/bin",
        tools / "lean4export/.lake/build/bin",
        tools / "bin",
        Path("/usr/local/bin"),
        Path("/usr/bin"),
        Path("/bin"),
    ]
    # Start from an allowlist. Never inherit shell hooks, LOT, Python, Lean
    # search paths, credentials, service overrides or comparator variables.
    env = {
        "HOME": str(home),
        "PATH": os.pathsep.join(map(str, dirs)),
        "LC_ALL": "C.UTF-8",
    }
    for key in ("TMPDIR", "LEAN_NUM_THREADS", "LEAN_STACK_SIZE_KB"):
        if os.environ.get(key):
            env[key] = os.environ[key]
    for name in ("lean", "lake", "nanoda_bin", "landrun", "lean4export"):
        binary = shutil.which(name, path=env["PATH"])
        if not binary:
            raise ValueError(f"missing {name} on the verification PATH")
        if name == "lean4export" and _sha(Path(binary)) != EXPORT:
            raise ValueError("wrong lean4export version")
    return env


def _accepted(output: str, node: str) -> bool:
    """Check the trusted preamble and both kernel receipts in addition to rc."""
    lines = output.splitlines()
    root = node == "root"
    launch = [i for i, s in enumerate(lines) if s.startswith("[check] comparator ")]
    if len(launch) != 1:
        return False
    before = lines[: launch[0]]
    summary = [s for s in before if s.startswith("[check] summary: ")]
    if len(summary) != 1:
        return False
    required = {
        "checker=check-v20",
        f"check_sh={CHECK[:12]}",
        f"manifest={MANIFEST[:12]}",
        "path=official" if root else "path=node",
        "seed=none",
        "ledger=skipped",
        "stopped_at=none",
    }
    if root:
        required.add("kind=root")
        if not any(s.startswith("[check] official: cold (") for s in before):
            return False
    elif not any(
        s.startswith((f"[check] node {node}:", f"[check] chain {node}:"))
        for s in before
    ):
        return False
    if not required.issubset(summary[0].split()):
        return False
    if f"[check] lean4export: the pinned one ({EXPORT[:16]})" not in before:
        return False
    after = lines[launch[0] + 1 :]
    receipts = (
        "nanoda kernel accepts the solution",
        "Lean default kernel accepts the solution",
        "Your solution is okay!",
    )
    return (
        all(after.count(marker) == 1 for marker in receipts)
        and after[-1] == receipts[-1]
    )


def _wire_child(
    workspace: Path,
    dag: Path,
    node: str,
    imports: Imports,
    snapshot: dict[Path, str],
) -> None:
    """Attach an exported child before the trusted checker snapshots Submission."""
    entries = [n for n in json.loads(dag.read_bytes())["nodes"] if n["id"] == node]
    if len(entries) != 1:
        raise ValueError("missing or duplicate child in frozen DAG")
    entry = entries[0]
    if "type_sha" in entry:
        key = json.dumps(
            {
                "imports": ["ChallengeDeps", "Mathlib"],
                "statement": entry["lean_statement"],
            },
            ensure_ascii=False,
            separators=(",", ":"),
            sort_keys=True,
        )
        if hashlib.sha256(key.encode()).hexdigest() != entry["type_sha"]:
            raise ValueError("frozen child type_sha mismatch")
    path = entry.get("lean_file")
    # A native LOT entry may already identify a dedicated Obl module.
    if path is None or path == "Submission.lean" or entry.get("module") != "Submission":
        return
    if (
        not isinstance(path, str)
        or not re.fullmatch(r"Submission(?:/[A-Za-z_][A-Za-z0-9_]*)+\.lean", path)
        or workspace / path not in snapshot
    ):
        raise ValueError("missing or unsafe child module")
    root = workspace / "Submission.lean"
    source = root.read_bytes().decode("utf-8-sig")
    module = path[:-5].split("/")
    existing = imports(source)
    if existing is None:
        raise ValueError("ambiguous Submission header")
    if module not in existing:
        if _sha(root) != snapshot[root] or root.stat().st_nlink != 1:
            raise ValueError("unsafe or changed Submission.lean")
        updated = "import " + ".".join(module) + "\n" + source
        if module not in (imports(updated) or []):
            raise ValueError("cannot attach child to Submission")
        root.write_bytes(updated.encode())
        snapshot[root] = hashlib.sha256(updated.encode()).hexdigest()


def check_ds(
    *,
    trusted: Path,
    workspace: Path,
    node: str = "root",
    run_dir: Path | None = None,
    dag_sha256: str | None = None,
) -> bool:
    """Run one check. Raise ValueError or OSError on any failure."""
    workspace = workspace.resolve(strict=True)
    if not trusted.is_absolute() or trusted.resolve().is_relative_to(workspace):
        raise ValueError("use an absolute trusted directory outside the workspace")
    trusted = trusted.resolve(strict=True)
    imports = _checker(trusted)
    snapshot = _candidate(workspace, trusted, imports)
    env = _environment()
    if node == "root":
        if run_dir is not None or dag_sha256 is not None:
            raise ValueError("the official cold root takes no tree state")
    else:
        if run_dir is None or not re.fullmatch(r"[\w][\w.-]*", node):
            raise ValueError("a child needs an id and an external run directory")
        run_dir = run_dir.resolve(strict=True)
        if run_dir.is_relative_to(workspace):
            raise ValueError("use an external frozen run directory")
        dag = run_dir / "dag.json"
        snapshot[dag] = _sha(dag)
        if dag_sha256 is not None and snapshot[dag] != dag_sha256:
            raise ValueError("frozen DAG digest mismatch")
        _wire_child(workspace, dag, node, imports, snapshot)
        env["HUMANIZE_RUN_DIR"] = str(run_dir)
    result = subprocess.run(
        ["/bin/bash", str(trusted / "check.sh"), node],
        cwd=workspace,
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
        check=False,
    )
    if result.returncode or not _accepted(result.stdout, node):
        raise ValueError(
            f"checker exit {result.returncode} or incomplete dual-kernel receipt"
        )
    after = _candidate(workspace, trusted, imports)
    if run_dir is not None:
        after[dag] = _sha(dag)
    if after != snapshot:
        raise ValueError("candidate or frozen DAG changed during verification")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trusted", type=Path, required=True)
    parser.add_argument("--workspace", type=Path, required=True)
    parser.add_argument("--node", default="root")
    parser.add_argument("--run-dir", type=Path)
    parser.add_argument("--dag-sha256")
    args = parser.parse_args()
    try:
        check_ds(**vars(args))
    except ValueError as exc:
        parser.error(str(exc))
    except OSError as exc:
        parser.error(f"verifier I/O failure ({exc.strerror})")
    print("Dual-kernel check passed for", args.node)


if __name__ == "__main__":
    main()
