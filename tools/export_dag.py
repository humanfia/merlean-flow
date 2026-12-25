"""Export MerLean's frozen child statements for the v20 Lean-Eval checker.

Use --plan WORKSPACE/.merlean/plan_store.json --run-dir NEW_EXTERNAL_DIR.
Set HUMANIZE_RUN_DIR to that directory for a subsequent check.sh CHILD_ID
from the workspace. Review the plan before freezing it and keep the export
outside the prover's control. The checker enforces IL-S and type equality.
Exporting a plan proves nothing and never substitutes for check.sh root.
"""

from __future__ import annotations

import argparse
import json
import re
from graphlib import TopologicalSorter
from pathlib import Path
from typing import Any


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate key in plan JSON")
    return data


def _node(key: str, source: dict[str, Any]) -> dict[str, Any]:
    if not re.fullmatch(r"[\w][\w.-]*", key) or source.get("id") != key:
        raise ValueError("invalid or mismatched node id")
    name = source.get("lean_decl")
    statement = source.get("statement")
    path = source.get("lean_file")
    if not isinstance(name, str) or not re.fullmatch(
        r"Submission(?:\.[^\W\d][\w'!?₀-₉ₐ-ₜ]*)+", name
    ):
        raise ValueError(f"{key} requires a qualified Submission declaration")
    if name.startswith("Submission.Submission."):
        # The checker itself also removes a leading Submission. from lean_name.
        raise ValueError(f"{key} has an ambiguous Submission prefix")
    if (
        not isinstance(statement, str)
        or not statement.strip()
        or statement.splitlines() != [statement]
        or ":=" in statement
    ):
        raise ValueError(f"{key} requires a single-line frozen type without :=")
    if not isinstance(path, str) or not re.fullmatch(
        r"Submission(?:/[A-Za-z_][A-Za-z0-9_]*)*\.lean", path
    ):
        raise ValueError(f"{key} has an invalid Submission source path")
    module = path.removesuffix(".lean").replace("/", ".")
    # Match lotcheck.module_of. Ordinary helpers must be imported by Submission.
    if not re.fullmatch(r"Submission\.Obl\.[A-Za-z_][A-Za-z0-9_]*", module):
        module = "Submission"
    deps = source.get("deps", [])
    if not isinstance(deps, list) or not all(isinstance(dep, str) for dep in deps):
        raise ValueError(f"{key} has invalid dependencies")
    entry = {
        "id": key,
        "lean_name": name.removeprefix("Submission."),
        "lean_statement": statement,
        "module": module,
        "lean_file": path,
        "deps": deps,
    }
    metadata = source.get("metadata", {})
    if not isinstance(metadata, dict):
        raise ValueError(f"{key} has invalid metadata")
    # Neither a signature hash nor a proof digest is a kernel type fingerprint.
    # Keep each supplied lock under its own name, without inferring either one.
    for field in ("type_sha", "signature_hash"):
        for obj in (source, metadata):
            value = obj.get(field)
            if value is None:
                continue
            if not isinstance(value, str) or not re.fullmatch("[a-fA-F0-9]{64}", value):
                raise ValueError(f"{key} has an invalid {field}")
            if field in entry and entry[field] != value:
                raise ValueError(f"{key} has conflicting {field} values")
            entry[field] = value
    return entry


def export_dag(plan: Path, run_dir: Path) -> Path:
    """Create a private, fresh HUMANIZE_RUN_DIR with one dag.json."""
    if plan.is_symlink() or plan.parent.is_symlink() or not plan.is_file():
        raise ValueError("expected a regular plan file outside symlinks")
    source = plan.resolve(strict=True)
    if source.parts[-2:] != (".merlean", "plan_store.json"):
        raise ValueError("expected WORKSPACE/.merlean/plan_store.json")
    target = run_dir.parent.resolve(strict=True) / run_dir.name
    if target.is_relative_to(source.parent.parent):
        raise ValueError("run directory must be outside the workspace")

    data = json.loads(
        source.read_text(encoding="utf-8"), object_pairs_hook=_unique_object
    )
    if not isinstance(data, dict) or data.get("schema_version") != 2:
        raise ValueError("expected a schema v2 MerLean plan")
    nodes = data.get("nodes")
    if (
        not isinstance(nodes, dict)
        or not nodes
        or not all(isinstance(n, dict) for n in nodes.values())
    ):
        raise ValueError("expected a nonempty node mapping")
    entries = [_node(key, nodes[key]) for key in sorted(nodes)]
    if any(dep not in nodes for entry in entries for dep in entry["deps"]):
        raise ValueError("plan references an unknown dependency")
    TopologicalSorter({n["id"]: n["deps"] for n in entries}).prepare()
    payload = (
        json.dumps({"nodes": entries}, ensure_ascii=False, indent=2) + "\n"
    ).encode()
    target.mkdir(mode=0o700)
    output = target / "dag.json"
    with output.open("xb") as stream:
        stream.write(payload)
    output.chmod(0o400)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--run-dir", type=Path, required=True)
    args = parser.parse_args()
    try:
        export_dag(args.plan, args.run_dir)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
