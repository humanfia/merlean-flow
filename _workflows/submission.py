"""Wire a Lean-Eval plan into the Lake targets, preserving protected files."""

from __future__ import annotations

import hashlib
import json
import re

from hmz.flows import EnvFileNotFound, FilesEnvMixin

from _core.plan_store import PlanNode, PlanStore

ROOT = "Submission.lean"
_HELPER = re.compile(r"Submission(?:/[A-Za-z_][A-Za-z0-9_]*)+\.lean")
_IMPORT = re.compile(
    r"(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+"
    r"(?:all[ \t]+)?([A-Za-z_][\w'.]*)"
)
_DIRECTIVE = re.compile(r"(?m)^[ \t]*(?:module|prelude)\b[^\n]*\n?")
_SKIP = re.compile(r'--[^\n]*|/-|-/|"(?:[^"\\]|\\.)*"')
_COMMENT = re.compile(r"/-|-/")
_FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|"
    r"run_cmd|include_str|elabCommand)\b|#eval\b"
)
_DEBUG_OPTION = re.compile(r"\bset_option\s+debug\.")
_ZERO_HEARTBEATS = re.compile(r"\bset_option\s+(?:synthInstance\.)?maxHeartbeats\s+0\b")
_UNSCOPED_SET_OPTION = re.compile(r"(?m)^[ \t]*set_option\b(?![^\n]*\bin\b)")


class SubmissionError(ValueError):
    """A local diagnostic for the prover, never a verification receipt."""


def mask_lean(text: str, *, strings: bool = True) -> str:
    """Keep offsets and newlines stable through strings and nested comments."""
    chunks = []
    start = 0
    pos = 0
    depth = 0
    while match := (_COMMENT if depth else _SKIP).search(text, pos):
        token = match[0]
        pos = match.end()
        if not depth:
            if token == "-/" or (not strings and token.startswith('"')):
                continue
            chunks.append(text[start : match.start()])
            start = match.start()
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
        if depth == 0:
            chunks.append(re.sub(r"[^\n]", " ", text[start:pos]))
            start = pos
    chunks.append(text[start:] if depth == 0 else re.sub(r"[^\n]", " ", text[start:]))
    return "".join(chunks)


def ds_type_sha(statement: str) -> str:
    """HMZProver's type key, frozen in the DS challenge context."""
    body = json.dumps(
        {"imports": ["ChallengeDeps", "Mathlib"], "statement": statement},
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    )
    return hashlib.sha256(body.encode()).hexdigest()


def verify_ds_types(store: PlanStore) -> None:
    for item in store.nodes.values():
        digest = ds_type_sha(item.statement)
        for saved in (item.type_sha, item.metadata.get("type_sha")):
            if saved is not None and saved != digest:
                raise SubmissionError(f"type_sha mismatch for {item.id}")
        item.type_sha = digest


def module_name(path: str) -> str:
    if not _HELPER.fullmatch(path):
        raise SubmissionError(f"invalid Submission helper path {path!r}")
    return path[:-5].replace("/", ".")


def imports(text: str) -> set[str]:
    return set(_IMPORT.findall(mask_lean(text.removeprefix("\ufeff"))))


def inject_imports(text: str, paths: set[str]) -> str:
    """Insert only missing module imports. Preserve BOM, directives and line endings."""
    bom = "\ufeff" if text.startswith("\ufeff") else ""
    source = text[len(bom) :]
    masked = mask_lean(source)
    missing = sorted(
        {module_name(path) for path in paths} - set(_IMPORT.findall(masked))
    )
    if not missing:
        return text
    first = _IMPORT.search(masked)
    if first:
        pos = first.start()
    else:
        pos = max((m.end() for m in _DIRECTIVE.finditer(masked)), default=0)
    newline = "\r\n" if "\r\n" in source else "\n"
    lines = "".join(f"import {mod}{newline}" for mod in missing)
    if pos and not source[:pos].endswith("\n"):
        lines = newline + lines
    return bom + source[:pos] + lines + source[pos:]


async def _read(workspace: FilesEnvMixin, path: str) -> str:
    try:
        return (await workspace.read(path)).decode("utf-8")
    except EnvFileNotFound as exc:
        raise SubmissionError(f"missing Lean source {path}") from exc


def preflight(path: str, source: str) -> None:
    masked = mask_lean(source.removeprefix("\ufeff"))
    if match := _FORBIDDEN.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{path}:{line}: forbidden {match[0]}")
    if match := _DEBUG_OPTION.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{path}:{line}: forbidden set_option debug.*")
    if match := _ZERO_HEARTBEATS.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{path}:{line}: forbidden unbounded maxHeartbeats 0")
    if path == ROOT and (match := _UNSCOPED_SET_OPTION.search(masked)):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(
            f"{path}:{line}: unscoped set_option in {ROOT} requires '... in <proof>'"
        )
    if re.search(r"\bimport\s+(?:all\s+)?«LeanPool»", masked):
        raise SubmissionError(f"{path}: remove quoted LeanPool import")
    for name in _IMPORT.findall(masked):
        if name.split(".")[0] == "LeanPool":
            raise SubmissionError(f"{path}: remove LeanPool import {name}")
        if name in {"Submission", "Solution", "Challenge"}:
            raise SubmissionError(f"{path}: invalid dependency {name}")


def preflight_solution(source: str, *, path: str = "Solution.lean") -> None:
    """Validate protected ``Solution.lean`` before root Stock Lean + nanoda checks."""
    masked = mask_lean(source.removeprefix("\ufeff"))
    if match := _FORBIDDEN.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{path}:{line}: forbidden {match[0]}")
    if match := _DEBUG_OPTION.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{path}:{line}: forbidden set_option debug.*")
    if match := _ZERO_HEARTBEATS.search(masked):
        line = masked.count("\n", 0, match.start()) + 1
        raise SubmissionError(f"{path}:{line}: forbidden unbounded maxHeartbeats 0")
    if re.search(r"\bimport\s+(?:all\s+)?«LeanPool»", masked):
        raise SubmissionError(f"{path}: remove quoted LeanPool import")
    found_imports = set(_IMPORT.findall(masked))
    for name in found_imports:
        if name.split(".")[0] == "LeanPool":
            raise SubmissionError(f"{path}: remove LeanPool import {name}")
        if name in {"Solution", "Challenge"}:
            raise SubmissionError(f"{path}: invalid dependency {name}")
    if "Submission" not in found_imports:
        raise SubmissionError(f"protected {path} must import Submission")


async def submission_closure(
    workspace: FilesEnvMixin, *, root_path: str = ROOT
) -> list[str]:
    """Return transitive ``Submission/*.lean`` modules imported from ``root_path``."""
    source = await _read(workspace, root_path)
    preflight(root_path, source)
    closure = await _closure(workspace, root_path, source)
    return [name for name in closure if name != root_path]


async def _closure(workspace: FilesEnvMixin, path: str, source: str) -> dict[str, str]:
    """Follow actual imports too, including helpers that have no DAG node."""
    seen: dict[str, str] = {}
    active: set[str] = set()

    async def visit(file: str, text: str) -> None:
        if file in active:
            raise SubmissionError(f"cyclic import at {file}")
        if file in seen:
            return
        active.add(file)
        if file != ROOT:
            preflight(file, text)
        for name in sorted(imports(text)):
            if name.startswith("Submission."):
                child = name.replace(".", "/") + ".lean"
                module_name(child)
                if child not in seen:
                    await visit(child, await _read(workspace, child))
        active.remove(file)
        seen[file] = text

    await visit(path, source)
    return seen


async def _write(workspace: FilesEnvMixin, path: str, old: str, new: str) -> None:
    # The local SDK follows links on write. Reject links in every component.
    execute = getattr(workspace, "exec", None)
    if execute is not None:
        parts = path.split("/")
        components = ["/".join(parts[: i + 1]) for i in range(len(parts))]
        guard = await execute(
            ["sh", "-c", 'for p do [ ! -L "$p" ] || exit 1; done', "sh", *components],
            timeout=10,
        )
        if guard.returncode:
            raise SubmissionError(f"unsafe path {path}")
    if await _read(workspace, path) != old:
        raise SubmissionError(f"concurrent edit to {path}, recheck required")
    await workspace.write(path, new.encode())


async def wire_submission(
    workspace: FilesEnvMixin, plan_store: PlanStore, node: PlanNode
) -> list[str]:
    """Call under the submission lock before every split build or child export.

    Add direct plan edges between files. A dependency in the same file contributes
    its own external edges. A child must also be reachable from the default Lake
    target while the target theorem still contains holes.
    """
    path = node.lean_file
    if path != ROOT and not path.startswith("Submission/"):
        return []
    if path != ROOT:
        module_name(path)
    root = await _read(workspace, ROOT)
    source = root if path == ROOT else await _read(workspace, path)
    required: set[str] = set()
    for nid in plan_store.dependency_cone(node.id):
        dep = plan_store.get_node(nid)
        if dep.lean_file != path:
            continue
        for did in dep.deps:
            dep_file = plan_store.get_node(did).lean_file
            if dep_file == path:
                continue
            if dep_file == ROOT:
                raise SubmissionError(f"{path} cannot depend on its importer {ROOT}")
            if dep_file.startswith("Submission/"):
                required.add(dep_file)

    wired = inject_imports(source, required)
    # Publish the import header even if a root proof still needs a prover.
    if path == ROOT and wired != root:
        await _write(workspace, ROOT, root, wired)
    closure = await _closure(workspace, path, wired)
    if path != ROOT:
        if wired != source:
            await _write(workspace, path, source, wired)
        patched = inject_imports(root, {path})
        if patched != root:
            await _write(workspace, ROOT, root, patched)
    else:
        solution = await _read(workspace, "Solution.lean")
        preflight_solution(solution, path="Solution.lean")
    return [name for name in closure if name != ROOT]
