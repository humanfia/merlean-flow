"""Zero-config 4-tier Seele lifecycle manager, standard CLI client, and Scheme C Stock Lean check.

Interacts with Seele via its standard CLI & OpenRPC protocol:
- ``seele manager start``
- ``seele worker start --join <endpoint>``
- ``seele build [--force] --json <PATH>``
- ``seele search [-k N] --json [--] <QUERY>``
- Optional ``stock_compat="scheme_c_v3"`` Stock Lean 4 compatibility check
- Environment variables: ``SEELE_ENDPOINT``, ``SEELE_ACCOUNT``, ``SEELE_STOCK_COMPAT``
"""

from __future__ import annotations

import asyncio
import fnmatch
import json
import os
import re
import shlex
import tomllib
import uuid
from collections.abc import AsyncIterator, Mapping, Sequence
from contextlib import AsyncExitStack, asynccontextmanager, suppress
from pathlib import Path
from typing import Any, Literal

from hmz.flows import EnvError, EnvFileNotFound, EnvPool, ShellEnvMixin
from pydantic import BaseModel, Field, StrictBool, model_validator

STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
PROTECTED_SEARCH_SOURCES: frozenset[str] = frozenset(
    {"mathlib", "core", "std", "init", "batteries", "lean4"}
)

SeeleTier = Literal["existing", "pool", "node", "local"]
StockCompatMode = Literal["auto", "scheme_c_v3", "off"]

_SORRY_RE = re.compile(
    r"\b(?:declaration uses [`']sorry[`']|sorry(?:Ax)?|admit)\b",
    re.IGNORECASE,
)
_AXIOM_RE = re.compile(
    r"depends on (?:non-standard )?axioms?(?: that are not allowed)?:\s*\[?([\w.,\s'«»]+)\]?",
    re.IGNORECASE,
)
_ENDPOINT_RE = re.compile(r"((?:tcp|unix)://[^\s\"']+)")
_LT_RUN_RE = re.compile(r"^lt-(.+)-k\d+$", re.IGNORECASE)
_NON_ALNUM_RE = re.compile(r"[^a-z0-9]+")
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[A-Z])(?=[A-Z][a-z])|(?<=[a-z0-9])(?=[A-Z])")
_COMPACT_DIGIT_SEP_RE = re.compile(r"_(?=[0-9])")
_IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_TOML_BARE_KEY_RE = re.compile(r"^[A-Za-z0-9_-]+$")
_DIAG_LOC_RE = re.compile(
    r"^(?:(?P<file>[^\s:]+\.lean):)?(?P<line>\d+):(?P<col>\d+):\s*(?:error:\s*)?(?P<text>.+)$",
    re.DOTALL,
)
_EXTERNAL_IMPORT_ROOTS: frozenset[str] = frozenset(
    {
        "Init",
        "Std",
        "Lean",
        "Lake",
        "Mathlib",
        "Batteries",
        "Qq",
        "Aesop",
        "ProofWidgets",
        "ImportGraph",
        "LeanSearchClient",
        "Plausible",
        "Cli",
        "LeanPool",
        "CFSG",
        "Stacks",
    }
)
_EXCLUDED_STAGE_ROOT_LIBS: frozenset[str] = frozenset(
    {"Challenge", "Solution", "Submission", "WorkspaceTest"}
)
_UNSOUND_TOKEN_RE = re.compile(r"\b(?:sorry|admit)\b")
_STOCK_UNSUPPORTED_RC = 204

_STOCK_SH_BOOTSTRAP = (
    's="$(command -v seele 2>/dev/null || true)"; p=""; '
    'case "$s" in */*) [ -x "${s%/*}/python" ] && p="${s%/*}/python" ;; esac; '
    'exec "${p:-python3}" -c "$1" "$2" "$3"'
)

_STOCK_COMPAT_PY_SCRIPT = """
import hashlib, json, os, secrets, sys
try:
    from seele.build import cli as _c
    from seele.cluster import api as _api
except ImportError as exc:
    sys.stderr.write(f"seele python client unavailable: {exc}\\n")
    sys.exit(204)

path = sys.argv[1]
force = sys.argv[2] == "1"
try:
    kind, data = _c._blob(path)
    params = {
        "kind": kind,
        "submission": secrets.token_hex(16),
        "account": os.environ.get(_api.ENV_ACCOUNT, ""),
        "blob": hashlib.sha256(data).hexdigest(),
        "stock_compat_mode": "scheme_c_v3",
    }
    if force:
        params["force"] = True
    client = _c._connect()
    try:
        client = _c._route(client)
        _c._upload(client, data)
        parts = []
        def _heard(method, p):
            if method == "build.progress" and p.get("submission") == params["submission"]:
                part = p.get("part")
                if isinstance(part, dict):
                    parts.append(part)
        raw = client.call("build.submit", params, on_notify=_heard)
        whole = _c.reassemble(raw, parts)
        if isinstance(whole, dict) and isinstance(raw, dict) and "parts" in raw:
            stock = (
                dict(whole["scheme_c_results"])
                if isinstance(whole.get("scheme_c_results"), dict)
                else {}
            )
            for part in parts:
                sc = part.get("scheme_c_results")
                if isinstance(sc, dict):
                    stock.update(sc)
            if stock or "scheme_c_results" in whole:
                whole = dict(whole, scheme_c_results=stock)
    finally:
        client.close()
except _api.RpcError as exc:
    if exc.code in (-32601, -32602):
        sys.stderr.write(f"scheme_c_v3 unsupported: {exc}\\n")
        sys.exit(204)
    sys.stderr.write(f"{exc}\\n")
    sys.exit(125)
except Exception as exc:
    sys.stderr.write(f"{exc}\\n")
    sys.exit(125)

sys.stdout.write(json.dumps(whole) + "\\n")
sys.exit(0 if isinstance(whole, dict) and whole.get("status") == "ok" else 1)
""".strip()


def normalize_problem_id(raw: str) -> str:
    """Normalize a problem identifier to lowercase ``[a-z0-9_]`` tokens."""
    return _NON_ALNUM_RE.sub("_", raw.lower()).strip("_")


def build_excluded_sources(
    *,
    exclude_same_problem: str = "",
    exclude_sources: Sequence[str] = (),
) -> tuple[str, ...]:
    """Build effective Seele search source/identifier exclusion patterns."""
    out: list[str] = []
    seen: set[str] = set()

    def add(pat: str) -> None:
        cleaned = pat.strip()
        if cleaned and cleaned not in seen:
            seen.add(cleaned)
            out.append(cleaned)

    raw_problem = exclude_same_problem.strip()
    if raw_problem:
        stems = [raw_problem]
        match = _LT_RUN_RE.match(raw_problem)
        if match:
            stems.append(match.group(1))
        for base in list(stems):
            decamel = _CAMEL_BOUNDARY_RE.sub("_", base)
            norm_u = normalize_problem_id(decamel)
            if norm_u and norm_u not in stems:
                stems.append(norm_u)
            norm_d = norm_u.replace("_", "-")
            if norm_d and norm_d not in stems:
                stems.append(norm_d)
        for stem in stems:
            if stem.lower() not in PROTECTED_SEARCH_SOURCES:
                add(stem)
            add(f"lt-{stem}-*")

    for extra in exclude_sources:
        add(str(extra))
    return tuple(out)


def source_excluded(source: str, patterns: Sequence[str]) -> bool:
    """Return True if ``source`` matches any exclusion pattern (exact, glob, or token-boundary)."""
    src = source.strip()
    if not src or not patterns:
        return False
    src_low = src.lower()
    src_norm = normalize_problem_id(src_low)
    padded_src = f"_{src_norm}_" if src_norm else ""
    for raw_pat in patterns:
        pat = str(raw_pat).strip()
        if not pat:
            continue
        pat_low = pat.lower()
        if src_low == pat_low:
            return True
        if any(ch in pat_low for ch in "*?["):
            if fnmatch.fnmatchcase(src_low, pat_low):
                return True
            if src_low not in PROTECTED_SEARCH_SOURCES and fnmatch.fnmatchcase(
                src_low.replace("_", "-"), pat_low.replace("_", "-")
            ):
                return True
            continue
        if src_low in PROTECTED_SEARCH_SOURCES:
            continue
        pat_norm = normalize_problem_id(_CAMEL_BOUNDARY_RE.sub("_", pat).lower())
        if pat_norm and padded_src and f"_{pat_norm}_" in padded_src:
            return True
        compact = _COMPACT_DIGIT_SEP_RE.sub("", pat_norm)
        if compact != pat_norm and f"_{compact}_" in padded_src:
            return True
    return False


def _identifier_excluded(value: str, patterns: Sequence[str]) -> bool:
    s = value.strip()
    if not s or not patterns:
        return False
    if source_excluded(s, patterns):
        return True
    decamel = _CAMEL_BOUNDARY_RE.sub("_", s)
    return decamel != s and source_excluded(decamel, patterns)


def filter_excluded_search_hits(
    hits: Sequence[Mapping[str, Any]],
    patterns: Sequence[str],
    *,
    account: str | None = None,
) -> list[dict[str, Any]]:
    """Filter raw Seele search hits against ``patterns`` while preserving Mathlib & own account."""
    out: list[dict[str, Any]] = []
    want_account = (account or "").strip()
    for raw_hit in hits:
        if not isinstance(raw_hit, Mapping):
            continue
        hit = dict(raw_hit)
        src = str(hit.get("source") or "")
        ds = str(hit.get("dataset") or "")
        if not src and ds:
            hit["source"] = ds
        src_low, ds_low = src.strip().lower(), ds.strip().lower()
        local_build = False
        if ds_low == "library" or src_low in ("library", "build"):
            raw_owner = hit.get("account")
            if raw_owner is None and isinstance(hit.get("metadata"), Mapping):
                raw_owner = hit["metadata"].get("account")
            owner = "" if raw_owner is None else raw_owner
            if not isinstance(owner, str):
                continue
            owner = owner.strip()
            if want_account and owner and owner != want_account:
                continue
            if source_excluded(owner, patterns):
                continue
            local_build = (
                src_low in ("build", "library")
                and bool(owner)
                and bool(want_account)
                and owner == want_account
            )
        if patterns:
            if (src and source_excluded(src, patterns)) or (
                ds and source_excluded(ds, patterns)
            ):
                continue
            protected = bool(src_low or ds_low) and all(
                not label or label in PROTECTED_SEARCH_SOURCES
                for label in (src_low, ds_low)
            )
            if (
                not protected
                and not local_build
                and any(
                    _identifier_excluded(str(hit[field]), patterns)
                    for field in (
                        "project",
                        "package",
                        "repo",
                        "module",
                        "name",
                        "file",
                        "path",
                    )
                    if hit.get(field)
                )
            ):
                continue
        out.append(hit)
    return out


def _strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("--", i):
            nl = text.find("\n", i)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i = min(i + 1, n)
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _extract_local_imports(source: str) -> list[str]:
    cleaned = _strip_lean_comments_and_strings(source)
    found: list[str] = []
    for match in _IMPORT_LINE_RE.finditer(cleaned):
        mod = match.group(1).strip(".")
        if not mod:
            continue
        root = mod.split(".", 1)[0]
        if root in _EXTERNAL_IMPORT_ROOTS:
            continue
        if mod not in found:
            found.append(mod)
    return found


def _toml_key(key: str) -> str:
    return (
        key if _TOML_BARE_KEY_RE.fullmatch(key) else json.dumps(key, ensure_ascii=False)
    )


def _toml_val(value: object) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int | float):
        return str(value)
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False).replace("\x7f", "\\u007F")
    if isinstance(value, list):
        return "[" + ", ".join(_toml_val(x) for x in value) + "]"
    if isinstance(value, dict):
        items = (f"{_toml_key(str(k))} = {_toml_val(value[k])}" for k in sorted(value))
        return "{" + ", ".join(items) + "}"
    return json.dumps(str(value), ensure_ascii=False)


def _flatten_toml_options(
    mapping: dict[str, Any], prefix: tuple[str, ...] = ()
) -> list[tuple[str, Any]]:
    out: list[tuple[str, Any]] = []
    for k in sorted(mapping):
        v = mapping[k]
        path = (*prefix, str(k))
        if isinstance(v, dict):
            out.extend(_flatten_toml_options(v, path))
        else:
            dotted = ".".join(_toml_key(part) for part in path)
            out.append((dotted, v))
    return out


def _render_staged_module_lakefile(
    cfg: dict[str, Any],
    *,
    target_lib: str,
    target_mod: str,
    staged_root_libs: set[str],
    staged_files: set[str],
    extra_default_targets: Sequence[str] = (),
) -> str:
    pkg_name = str(cfg.get("name") or "merlean_stage")
    default_targets = list(dict.fromkeys([target_lib, *extra_default_targets]))
    lines: list[str] = [
        f"name = {_toml_val(pkg_name)}",
        f"defaultTargets = {_toml_val(default_targets)}",
    ]
    for list_key in ("moreLeanArgs", "weakLeanArgs"):
        vals = cfg.get(list_key)
        if isinstance(vals, list) and all(isinstance(x, str) for x in vals):
            lines.append(f"{list_key} = {_toml_val(vals)}")

    lean_opts = cfg.get("leanOptions")
    if isinstance(lean_opts, dict) and lean_opts:
        lines.append("")
        lines.append("[leanOptions]")
        for dotted_key, opt_val in _flatten_toml_options(lean_opts):
            lines.append(f"{dotted_key} = {_toml_val(opt_val)}")

    raw_requires = cfg.get("require")
    if isinstance(raw_requires, list):
        for req in raw_requires:
            if not isinstance(req, dict):
                continue
            lines.append("")
            lines.append("[[require]]")
            for k in sorted(req):
                lines.append(f"{_toml_key(str(k))} = {_toml_val(req[k])}")

    declared_libs: dict[str, dict[str, Any]] = {}
    raw_libs = cfg.get("lean_lib")
    if isinstance(raw_libs, list):
        for lib in raw_libs:
            if isinstance(lib, dict) and isinstance(lib.get("name"), str):
                declared_libs[lib["name"]] = lib

    for root in sorted(staged_root_libs | set(default_targets)):
        lines.append("")
        lines.append("[[lean_lib]]")
        orig = declared_libs.get(root)
        lines.append(f"name = {_toml_val(root)}")
        has_submodules = any(p.startswith(f"{root}/") for p in staged_files)
        has_root_file = f"{root}.lean" in staged_files
        if root == target_lib:
            lines.append(f"roots = [{_toml_val(target_mod)}]")
            if has_submodules:
                glob_pat = f"{root}.*" if has_root_file else f"{root}.+"
                lines.append(f"globs = [{_toml_val(glob_pat)}]")
            else:
                lines.append(f"globs = [{_toml_val(target_mod)}]")
        elif root in extra_default_targets and has_root_file and not has_submodules:
            lines.append(f"roots = [{_toml_val(root)}]")
            lines.append(f"globs = [{_toml_val(root)}]")
        elif has_submodules:
            glob_pat = f"{root}.*" if has_root_file else f"{root}.+"
            lines.append(f"globs = [{_toml_val(glob_pat)}]")
        if orig is not None:
            for k in ("moreLeanArgs", "weakLeanArgs"):
                if k in orig:
                    lines.append(f"{k} = {_toml_val(orig[k])}")
            lib_opts = orig.get("leanOptions")
            if isinstance(lib_opts, dict) and lib_opts:
                lines.append(f"leanOptions = {_toml_val(lib_opts)}")

    lines.append("")
    return "\n".join(lines)


class SeeleMessage(BaseModel):
    """A single diagnostic message emitted by ``seele build --json``."""

    severity: str = "info"
    file: str = ""
    line: int = 0
    column: int = 0
    text: str = ""

    @model_validator(mode="before")
    @classmethod
    def _unpack_pos(cls, data: Any) -> Any:
        if isinstance(data, dict) and "pos" in data:
            pos = data.get("pos") or {}
            merged = dict(data)
            if isinstance(pos, dict):
                merged.setdefault("line", int(pos.get("line", 0)))
                merged.setdefault("column", int(pos.get("column", 0)))
            return merged
        return data


class SeeleModuleResult(BaseModel):
    """Per-module status from ``seele build --json``."""

    name: str
    state: Literal["built", "cached", "failed", "infra"]
    messages: list[SeeleMessage] = Field(default_factory=list)


class SeeleFileStatus(BaseModel):
    """Per-file status from ``seele build --json``."""

    file: str
    status: str
    clean: StrictBool | None = None
    error_kind: str | None = None


class SeeleBuildResult(BaseModel):
    """Structured result of ``seele build [--force] --json <PATH>``."""

    status: Literal["ok", "failed"]
    modules: list[SeeleModuleResult] = Field(default_factory=list)
    files: list[SeeleFileStatus] = Field(default_factory=list)
    messages: list[SeeleMessage] = Field(default_factory=list)
    error: str | None = None
    error_kind: str | None = None
    clean: StrictBool | None = None
    retryable: StrictBool | None = None
    attempts: int = 1

    @property
    def all_messages(self) -> list[SeeleMessage]:
        return [*self.messages, *(msg for mod in self.modules for msg in mod.messages)]

    @property
    def has_infra_fault(self) -> bool:
        return (
            self.error_kind == "infra"
            or any(mod.state == "infra" for mod in self.modules)
            or any(f.status == "infra" or f.error_kind == "infra" for f in self.files)
        )

    @property
    def error_messages(self) -> list[SeeleMessage]:
        return [m for m in self.all_messages if m.severity.lower() == "error"]

    @property
    def has_valid_verdict(self) -> bool:
        """Check positive evidence before applying workflow-specific axiom policy."""
        return (
            self.status == "ok"
            and self.clean is not False
            and self.error is None
            and self.error_kind is None
            and bool(self.modules)
            and all(m.name and m.state in ("built", "cached") for m in self.modules)
            and all(
                f.file
                and f.status == "ok"
                and f.clean is not False
                and f.error_kind is None
                for f in self.files
            )
        )

    def covers_single_file(self, path: str) -> bool:
        """The CLI uploads a single file as one content-addressed module."""
        if len(self.files) != 1:
            return False
        file = self.files[0].file.removeprefix("./")
        if file == path.removeprefix("./"):
            return True
        return (
            re.fullmatch(r"Seele/S[0-9a-f]{64}\.lean", file) is not None
            and len(self.modules) == 1
            and self.modules[0].name == file.removesuffix(".lean").replace("/", ".")
        )

    @property
    def warning_messages(self) -> list[SeeleMessage]:
        return [m for m in self.all_messages if m.severity.lower() == "warning"]

    @property
    def has_sorry_or_admit(self) -> bool:
        for msg in self.all_messages:
            if _SORRY_RE.search(msg.text):
                return True
        return bool(self.error and _SORRY_RE.search(self.error))

    @property
    def non_standard_axioms(self) -> list[str]:
        found: list[str] = []
        texts = [m.text for m in self.all_messages]
        if self.error:
            texts.append(self.error)
        for text in texts:
            for match in _AXIOM_RE.finditer(text):
                raw_names = match.group(1)
                for candidate in re.split(r"[,\s]+", raw_names.strip()):
                    cleaned = candidate.strip().strip("'\"")
                    if (
                        cleaned
                        and cleaned not in STANDARD_LEAN_AXIOMS
                        and cleaned not in found
                    ):
                        found.append(cleaned)
        return found

    @property
    def is_clean_kernel_proof(self) -> bool:
        """True iff build succeeded with zero errors, zero infra faults, zero sorry, and standard axioms only."""
        return (
            self.has_valid_verdict
            and not self.error_messages
            and not self.has_sorry_or_admit
            and not self.non_standard_axioms
        )


class SeeleSearchHit(BaseModel):
    """A single hit returned by ``seele search --json``."""

    name: str
    module: str = ""
    source: str = "mathlib"
    signature: str = ""
    doc: str = ""
    score: float = 0.0

    @model_validator(mode="before")
    @classmethod
    def _normalize_hit(cls, data: Any) -> Any:
        if not isinstance(data, dict):
            return data
        merged = dict(data)
        if merged.get("name") is None:
            merged["name"] = "(unnamed)"
        if merged.get("module") is None:
            merged["module"] = ""
        if merged.get("source") is None:
            merged["source"] = merged.get("dataset") or "mathlib"
        if not merged.get("signature") and isinstance(merged.get("statement"), str):
            merged["signature"] = merged["statement"]
        raw_doc = merged.get("doc")
        if raw_doc is None or isinstance(raw_doc, int):
            # In Seele's OpenRPC Hit schema, `doc` is an integer index row ID.
            merged["doc"] = ""
        return merged


class SeeleSearchResult(BaseModel):
    """Structured result of ``seele search [-k N] --json [--] <QUERY>``."""

    query: str
    hits: list[SeeleSearchHit] = Field(default_factory=list)
    error: str | None = None


def _env_prefix(endpoint: str | None, account: str | None) -> list[str]:
    prefix = ["env"]
    if endpoint:
        prefix.append(f"SEELE_ENDPOINT={endpoint}")
    if account:
        prefix.append(f"SEELE_ACCOUNT={account}")
    return prefix if len(prefix) > 1 else []


def _build_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """Reject build records with ambiguous fields."""
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate Seele build field")
    return result


def _extract_json_payload(raw: str) -> Any:
    text = raw.strip()
    if not text:
        raise ValueError("empty JSON output")
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        for line in reversed(text.splitlines()):
            candidate = line.strip()
            if candidate.startswith(("{", "[")):
                return json.loads(candidate)
        raise


def _unwrap_search_hits(payload: Any) -> list[dict[str, Any]]:
    """Unwrap both Seele's ``list[QueryResult]`` output and flat hit lists/dicts."""
    raw_items: list[Any]
    if isinstance(payload, list):
        raw_items = payload
    elif isinstance(payload, dict):
        raw_items = list(payload.get("results") or payload.get("hits") or [])
    else:
        return []

    hits: list[dict[str, Any]] = []
    for item in raw_items:
        if not isinstance(item, dict):
            continue
        nested = item.get("hits")
        if isinstance(nested, list) and ("verdict" in item or "query" in item):
            hits.extend(h for h in nested if isinstance(h, dict))
        else:
            hits.append(item)
    return hits


def _parse_service_spec(spec: str) -> str | None:
    """Extract service name from ``@service[:<name>]`` or ``service[:<name>]``."""
    raw = spec.strip()
    if raw in ("@service", "service"):
        return "default"
    for prefix in ("@service:", "service:"):
        if raw.startswith(prefix):
            name = raw[len(prefix) :].strip()
            if not name or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,63}", name):
                raise ValueError(f"invalid Seele service specifier: {spec!r}")
            return name
    return None


def _normalize_stock_compat(mode: str) -> StockCompatMode:
    cleaned = mode.strip().lower()
    if cleaned in ("auto", "scheme_c_v3", "off"):
        return cleaned  # type: ignore[return-value]
    raise ValueError(
        f"invalid stock_compat mode {mode!r}; expected 'auto', 'scheme_c_v3', or 'off'"
    )


def _stock_row_error_messages(
    mod_name: str, row: Mapping[str, Any]
) -> list[SeeleMessage]:
    row_file = str(
        row.get("file") or (f"{mod_name.replace('.', '/')}.lean" if mod_name else "")
    )
    msgs: list[SeeleMessage] = []
    raw_diags = row.get("diagnostics")
    if isinstance(raw_diags, list):
        for item in raw_diags:
            if isinstance(item, Mapping):
                pos = item.get("pos") if isinstance(item.get("pos"), Mapping) else {}
                line = int(item.get("line", pos.get("line", 0)) or 0)
                col = int(item.get("column", pos.get("column", 0)) or 0)
                text = str(
                    item.get("text") or item.get("data") or item.get("message") or item
                )
                file_name = str(item.get("file") or row_file)
                msgs.append(
                    SeeleMessage(
                        severity="error",
                        file=file_name,
                        line=line,
                        column=col,
                        text=text,
                    )
                )
            elif item is not None:
                raw_text = str(item).strip()
                if not raw_text:
                    continue
                loc = _DIAG_LOC_RE.match(raw_text)
                if loc:
                    msgs.append(
                        SeeleMessage(
                            severity="error",
                            file=loc.group("file") or row_file,
                            line=int(loc.group("line")),
                            column=int(loc.group("col")),
                            text=loc.group("text").strip(),
                        )
                    )
                else:
                    msgs.append(
                        SeeleMessage(
                            severity="error",
                            file=row_file,
                            text=raw_text,
                        )
                    )

    status = row.get("status")
    if status == "adapted_pass" or row.get("source_modified") is True:
        rules = row.get("applied_rules")
        rule_desc = list(rules) if isinstance(rules, list) else []
        msgs.append(
            SeeleMessage(
                severity="error",
                file=row_file,
                text=(
                    f"Stock Lean compatibility check required source adaptation "
                    f"(module={mod_name}, rules={rule_desc}); proof exceeded default "
                    "Stock Lean limits (maxHeartbeats=200000 / synthInstance.maxHeartbeats=20000) "
                    "— simplify tactics or add a scoped `set_option ... in` inside the proof"
                ),
            )
        )
    nanoda_chk = row.get("nanoda_check")
    if row.get("nanoda_only_divergences") or (
        isinstance(nanoda_chk, Mapping) and nanoda_chk.get("verdict") == "fail"
    ):
        msgs.append(
            SeeleMessage(
                severity="error",
                file=row_file,
                text=f"nanoda kernel check rejected {mod_name}",
            )
        )
    if not msgs:
        msgs.append(
            SeeleMessage(
                severity="error",
                file=row_file,
                text=f"Stock Lean compatibility check failed ({status}) for {mod_name}",
            )
        )
    return msgs


def _apply_scheme_c_verdicts(
    result: SeeleBuildResult, stock: Mapping[str, Any]
) -> SeeleBuildResult:
    """Convert non-native ``scheme_c_results`` into compiler ``verdict`` diagnostics."""
    bad_by_mod: dict[str, list[SeeleMessage]] = {}
    bad_files: set[str] = set()
    for mod_name, row in stock.items():
        nanoda_chk = row.get("nanoda_check")
        is_native_ok = (
            row.get("status") == "native_pass"
            and row.get("source_modified") is not True
            and row.get("stock_verified") is not False
            and not row.get("nanoda_only_divergences")
            and not (
                isinstance(nanoda_chk, Mapping) and nanoda_chk.get("verdict") == "fail"
            )
        )
        if not is_native_ok:
            msgs = _stock_row_error_messages(mod_name, row)
            bad_by_mod[mod_name] = msgs
            row_file = str(
                row.get("file")
                or (f"{mod_name.replace('.', '/')}.lean" if mod_name else "")
            ).removeprefix("./")
            if row_file:
                bad_files.add(row_file)

    if not bad_by_mod:
        return result

    seen_mods: set[str] = set()
    updated_modules: list[SeeleModuleResult] = []
    for mod in result.modules:
        extra = bad_by_mod.get(mod.name)
        if extra is not None:
            seen_mods.add(mod.name)
            updated_modules.append(
                mod.model_copy(
                    update={
                        "state": "failed",
                        "messages": [*mod.messages, *extra],
                    }
                )
            )
        else:
            updated_modules.append(mod)
    for mod_name, extra in bad_by_mod.items():
        if mod_name not in seen_mods:
            updated_modules.append(
                SeeleModuleResult(name=mod_name, state="failed", messages=extra)
            )

    updated_files = [
        f.model_copy(update={"status": "failed", "clean": False})
        if f.file.removeprefix("./") in bad_files
        else f
        for f in result.files
    ]
    first_msg = next(iter(bad_by_mod.values()))[0].text
    return result.model_copy(
        update={
            "status": "failed",
            "clean": False,
            "error_kind": "verdict",
            "error": result.error or first_msg,
            "modules": updated_modules,
            "files": updated_files,
        }
    )


class SeeleClient:
    """Async wrapper over the standard ``seele`` CLI (`build`, `search`, and Scheme C check)."""

    def __init__(
        self,
        env: ShellEnvMixin,
        *,
        endpoint: str,
        account: str | None = None,
        tier: SeeleTier = "local",
        max_infra_retries: int = 3,
        retry_delay_seconds: float = 0.25,
        exclude_sources: tuple[str, ...] = (),
        exclude_same_problem: str = "",
        stock_compat: StockCompatMode = "auto",
        service_backed: bool = False,
    ) -> None:
        self._env = env
        self.endpoint = endpoint
        self.account = account
        self.tier: SeeleTier = tier
        self.max_infra_retries = max(1, max_infra_retries)
        self.retry_delay_seconds = max(0.0, retry_delay_seconds)
        self.exclude_sources: tuple[str, ...] = tuple(
            s.strip() for s in exclude_sources if s and s.strip()
        )
        self.exclude_same_problem: str = exclude_same_problem.strip()
        self.stock_compat: StockCompatMode = _normalize_stock_compat(stock_compat)
        self._service_backed = service_backed
        self._is_lake_project: bool | None = None

    @property
    def effective_stock_compat(self) -> Literal["scheme_c_v3", "off"]:
        """Resolve ``stock_compat`` (`scheme_c_v3` on live `@service` bridges or explicit opt-in)."""
        if self.stock_compat == "scheme_c_v3":
            return "scheme_c_v3"
        if self.stock_compat == "off":
            return "off"
        env_raw = os.environ.get("SEELE_STOCK_COMPAT", "").strip()
        if env_raw:
            resolved = _normalize_stock_compat(env_raw)
            if resolved != "auto":
                return resolved
        return "scheme_c_v3" if self._service_backed else "off"

    @property
    def effective_excluded_sources(self) -> tuple[str, ...]:
        """Effective benchmark anti-same-problem Seele search exclusion patterns."""
        return build_excluded_sources(
            exclude_same_problem=self.exclude_same_problem,
            exclude_sources=self.exclude_sources,
        )

    def anti_copy_prompt_notice(self) -> str:
        """Prompt guard keeping online literature search ON while forbidding same-problem Lean copying."""
        patterns = self.effective_excluded_sources
        if not patterns:
            return ""
        return (
            "ANTI_SAME_PROBLEM_LEAN_GUARD: Online mathematical literature search (arXiv, "
            "Stacks Project, MathOverflow) is enabled, but NEVER copy or quote Lean code "
            f"from same-problem Seele sources matching {list(patterns)}.\n"
        )

    def shell_env_assignment(self) -> str:
        """Return ``SEELE_ENDPOINT=... [SEELE_ACCOUNT=...]`` for agent shell prompts."""
        parts = [f"SEELE_ENDPOINT={shlex.quote(self.endpoint)}"]
        if self.account:
            parts.append(f"SEELE_ACCOUNT={shlex.quote(self.account)}")
        return " ".join(parts)

    async def _read_env_text(self, rel_path: str) -> str | None:
        read_fn = getattr(self._env, "read", None)
        if not callable(read_fn):
            return None
        try:
            raw = await read_fn(rel_path)
        except EnvFileNotFound:
            return None
        except Exception:
            return None
        return raw.decode("utf-8") if isinstance(raw, bytes) else str(raw)

    async def _detect_lake_project(self) -> bool:
        if self._is_lake_project is not None:
            return self._is_lake_project
        read_fn = getattr(self._env, "read", None)
        if not callable(read_fn):
            self._is_lake_project = False
            return False
        for cfg_name in ("lakefile.toml", "lakefile.lean"):
            try:
                await read_fn(cfg_name)
                self._is_lake_project = True
                return True
            except EnvFileNotFound:
                continue
            except Exception:
                continue
        self._is_lake_project = False
        return False

    @staticmethod
    def _glob_matches_mod(glob_pat: str, mod_name: str) -> bool:
        if glob_pat.endswith(".*"):
            base = glob_pat[:-2]
            return mod_name == base or mod_name.startswith(f"{base}.")
        if glob_pat.endswith(".+"):
            base = glob_pat[:-2]
            return mod_name.startswith(f"{base}.")
        return mod_name == glob_pat

    async def _is_module_reachable_from_default_targets(
        self, lake_cfg: dict[str, Any], norm_path: str
    ) -> bool:
        if not norm_path.endswith(".lean"):
            return True
        target_mod = norm_path.removesuffix(".lean").replace("/", ".")
        target_root = target_mod.split(".", 1)[0]
        raw_targets = lake_cfg.get("defaultTargets")
        default_targets = (
            [str(t) for t in raw_targets if isinstance(t, str)]
            if isinstance(raw_targets, list)
            else []
        )
        if not default_targets:
            return False

        declared_libs: dict[str, dict[str, Any]] = {}
        raw_libs = lake_cfg.get("lean_lib")
        if isinstance(raw_libs, list):
            for lib in raw_libs:
                if isinstance(lib, dict) and isinstance(lib.get("name"), str):
                    declared_libs[lib["name"]] = lib

        if target_root in default_targets:
            if norm_path == f"{target_root}.lean":
                return True
            lib_cfg = declared_libs.get(target_root) or {}
            raw_globs = lib_cfg.get("globs")
            globs = (
                [raw_globs]
                if isinstance(raw_globs, str)
                else [str(g) for g in raw_globs if isinstance(g, str)]
                if isinstance(raw_globs, list)
                else [target_root]
            )
            if any(self._glob_matches_mod(g, target_mod) for g in globs):
                return True

        # Follow transitive local imports reachable from defaultTargets root `.lean` files.
        queue: list[str] = list(default_targets)
        visited: set[str] = set()
        while queue:
            mod_name = queue.pop(0)
            if mod_name in visited:
                continue
            visited.add(mod_name)
            src = await self._read_env_text(f"{mod_name.replace('.', '/')}.lean")
            if not src:
                continue
            for imp in _extract_local_imports(src):
                if imp == target_mod:
                    return True
                if imp not in visited:
                    queue.append(imp)
        return False

    async def _stage_isolated_lake_module(
        self,
        norm_path: str,
        *,
        lake_cfg: dict[str, Any],
        raw_toolchain: str,
        target_src: str,
        required_paths: Sequence[str] = (),
        include_solution: bool = False,
    ) -> str | None:
        write_fn = getattr(self._env, "write", None)
        if not callable(write_fn):
            return None

        raw_manifest = await self._read_env_text("lake-manifest.json")
        requires = lake_cfg.get("require")
        has_requires = isinstance(requires, list) and len(requires) > 0
        if has_requires and raw_manifest is None:
            return None

        target_mod = norm_path.removesuffix(".lean").replace("/", ".")
        target_lib = target_mod.split(".", 1)[0]
        stage_dir = f".merlean/stage_{uuid.uuid4().hex[:10]}"

        staged_files: set[str] = {norm_path}
        staged_root_libs: set[str] = {target_lib}
        local_deps: dict[str, str] = {}
        pending_mods: list[str] = list(_extract_local_imports(target_src))
        for req_path in required_paths:
            clean_req = req_path.removeprefix("./")
            if clean_req.endswith(".lean"):
                req_mod = clean_req.removesuffix(".lean").replace("/", ".")
                if req_mod not in pending_mods:
                    pending_mods.append(req_mod)

        extra_default_targets: list[str] = []
        if include_solution and norm_path != "Solution.lean":
            sol_src = await self._read_env_text("Solution.lean")
            if sol_src is not None and not _UNSOUND_TOKEN_RE.search(
                _strip_lean_comments_and_strings(sol_src)
            ):
                local_deps["Solution.lean"] = sol_src
                staged_root_libs.add("Solution")
                extra_default_targets.append("Solution")
                for imp in _extract_local_imports(sol_src):
                    if imp not in pending_mods:
                        pending_mods.append(imp)

        raw_libs = lake_cfg.get("lean_lib")
        if isinstance(raw_libs, list):
            for lib_entry in raw_libs:
                if not isinstance(lib_entry, dict):
                    continue
                lib_name = lib_entry.get("name")
                if (
                    not isinstance(lib_name, str)
                    or not lib_name
                    or lib_name in _EXCLUDED_STAGE_ROOT_LIBS
                    or lib_name == target_lib
                ):
                    continue
                cand_rel = f"{lib_name.replace('.', '/')}.lean"
                cand_src = await self._read_env_text(cand_rel)
                if cand_src is not None and not _UNSOUND_TOKEN_RE.search(
                    _strip_lean_comments_and_strings(cand_src)
                ):
                    local_deps[cand_rel] = cand_src
                    staged_root_libs.add(lib_name.split(".", 1)[0])
                    for imp in _extract_local_imports(cand_src):
                        if imp not in pending_mods:
                            pending_mods.append(imp)

        inspected: set[str] = {target_mod}
        while pending_mods:
            mod_name = pending_mods.pop(0)
            if mod_name in inspected:
                continue
            inspected.add(mod_name)
            root = mod_name.split(".", 1)[0]
            if root in _EXTERNAL_IMPORT_ROOTS or root == "Challenge":
                continue
            rel_path = f"{mod_name.replace('.', '/')}.lean"
            if rel_path == norm_path or rel_path in local_deps:
                continue
            dep_src = await self._read_env_text(rel_path)
            if dep_src is None:
                continue
            local_deps[rel_path] = dep_src
            staged_root_libs.add(root)
            for imp in _extract_local_imports(dep_src):
                if imp not in inspected and imp not in pending_mods:
                    pending_mods.append(imp)

        await write_fn(f"{stage_dir}/{norm_path}", target_src.encode("utf-8"))
        for rel_path, dep_src in sorted(local_deps.items()):
            await write_fn(f"{stage_dir}/{rel_path}", dep_src.encode("utf-8"))
            staged_files.add(rel_path)

        await write_fn(f"{stage_dir}/lean-toolchain", raw_toolchain.encode("utf-8"))
        if raw_manifest is not None:
            await write_fn(
                f"{stage_dir}/lake-manifest.json", raw_manifest.encode("utf-8")
            )
        staged_toml = _render_staged_module_lakefile(
            lake_cfg,
            target_lib=target_lib,
            target_mod=target_mod,
            staged_root_libs=staged_root_libs,
            staged_files=staged_files,
            extra_default_targets=extra_default_targets,
        )
        await write_fn(f"{stage_dir}/lakefile.toml", staged_toml.encode("utf-8"))
        return stage_dir

    @staticmethod
    def _strip_stage_prefix(
        parsed: SeeleBuildResult, stage_dir: str
    ) -> SeeleBuildResult:
        prefix = f"{stage_dir.strip('/')}/"

        def clean_file(f: str) -> str:
            norm = f.removeprefix("./")
            return norm.removeprefix(prefix) if norm.startswith(prefix) else f

        new_files = [
            f.model_copy(update={"file": clean_file(f.file)}) for f in parsed.files
        ]
        new_msgs = [
            msg.model_copy(update={"file": clean_file(msg.file)}) if msg.file else msg
            for msg in parsed.messages
        ]
        new_mods = [
            mod.model_copy(
                update={
                    "messages": [
                        msg.model_copy(update={"file": clean_file(msg.file)})
                        if msg.file
                        else msg
                        for msg in mod.messages
                    ]
                }
            )
            for mod in parsed.modules
        ]
        return parsed.model_copy(
            update={"files": new_files, "messages": new_msgs, "modules": new_mods}
        )

    @staticmethod
    def _scope_project_build(
        parsed: SeeleBuildResult,
        requested_path: str,
        required_paths: tuple[str, ...] = (),
    ) -> SeeleBuildResult:
        """A default-target build is evidence only for files it actually built."""
        path = requested_path.removeprefix("./")
        if not path or path == "." or parsed.has_infra_fault:
            return parsed
        root = path == "Submission.lean"
        files = {f.file.removeprefix("./"): f for f in parsed.files}
        modules = {m.name: m for m in parsed.modules}
        required = {path, *(p.removeprefix("./") for p in required_paths)}
        if root:
            # Only the immutable Challenge template may still contain holes.
            required.add("Solution.lean")
            required.update(f for f in files if f != "Challenge.lean")
        names = {f.removesuffix(".lean").replace("/", ".") for f in required}
        missing = sorted((required - files.keys()) | (names - modules.keys()))
        error = parsed.error
        if missing:
            error = (
                f"missing Lake build evidence for {', '.join(missing)} (check imports)"
            )
        elif len(files) != len(parsed.files) or len(modules) != len(parsed.modules):
            error = "duplicate project file or module verdict"
        elif any(
            files[f].status != "ok"
            or files[f].clean is not True
            or files[f].error_kind is not None
            for f in required
        ) or any(modules[name].state not in ("built", "cached") for name in names):
            error = error or f"unclean Lake verdict for {path}"
        elif parsed.status == "failed" and not (
            any(m.state == "failed" for m in parsed.modules)
            or any(f.status != "ok" or f.clean is False for f in parsed.files)
        ):
            error = error or "unexplained project failure"

        def keep_message(msg: SeeleMessage) -> bool:
            file = msg.file.removeprefix("./")
            return not file or file in required or (root and file != "Challenge.lean")

        scoped_modules = []
        for mod in parsed.modules:
            if root and mod.name == "Challenge":
                continue
            if not root and mod.name not in names:
                continue
            if mod.state not in ("built", "cached"):
                error = error or f"failed Lake module {mod.name}"
            scoped_modules.append(mod)
        result = parsed.model_copy(
            update={
                "files": [
                    f for f in parsed.files if f.file.removeprefix("./") in required
                ],
                "modules": scoped_modules,
                "messages": [m for m in parsed.messages if keep_message(m)],
                "error": error,
                "error_kind": "verdict" if error else None,
                "status": "failed" if error else "ok",
                "clean": not error,
            }
        )
        if result.error_messages:
            return result.model_copy(update={"status": "failed", "clean": False})
        return result

    async def _exec_build_with_retries(
        self,
        cli_target: str,
        *,
        force: bool,
        timeout: float,
        scope_path: str | None = None,
        required_paths: tuple[str, ...] = (),
        stage_dir: str | None = None,
    ) -> SeeleBuildResult:
        for attempt in range(1, self.max_infra_retries + 1):
            argv = [*_env_prefix(self.endpoint, self.account), "seele", "build"]
            if force or attempt > 1:
                argv.append("--force")
            argv.extend(["--json", cli_target])
            try:
                exec_res = await self._env.exec(argv, timeout=timeout)
            except (EnvError, OSError) as exc:
                parsed = SeeleBuildResult(
                    status="failed",
                    error_kind="infra",
                    error=f"seele build unavailable ({type(exc).__name__})",
                    attempts=attempt,
                )
            else:
                parsed = self._parse_build_output(
                    exec_res.returncode,
                    exec_res.stdout,
                    exec_res.stderr,
                    attempt=attempt,
                )
            if stage_dir is not None and not parsed.has_infra_fault:
                parsed = self._strip_stage_prefix(parsed, stage_dir)
            if scope_path is not None and not parsed.has_infra_fault:
                parsed = self._scope_project_build(parsed, scope_path, required_paths)
            elif (
                scope_path is None
                and parsed.status == "ok"
                and cli_target.endswith(".lean")
                and not parsed.covers_single_file(cli_target)
            ):
                return SeeleBuildResult(
                    status="failed",
                    error_kind="infra",
                    error="seele did not return a verdict for the requested file",
                    attempts=attempt,
                )
            if (
                not parsed.has_infra_fault
                or parsed.retryable is False
                or attempt == self.max_infra_retries
            ):
                return parsed
            if self.retry_delay_seconds > 0:
                await asyncio.sleep(self.retry_delay_seconds * 2 ** (attempt - 1))
        raise AssertionError("empty build attempt budget")

    async def _exec_stock_compat_with_retries(
        self,
        cli_target: str,
        *,
        force: bool,
        timeout: float,
        scope_path: str | None = None,
        required_paths: tuple[str, ...] = (),
        stage_dir: str | None = None,
    ) -> SeeleBuildResult | None:
        allow_fallback = (
            self.stock_compat == "auto"
            and not os.environ.get("SEELE_STOCK_COMPAT", "").strip()
        )
        for attempt in range(1, self.max_infra_retries + 1):
            argv = [
                *_env_prefix(self.endpoint, self.account),
                "sh",
                "-c",
                _STOCK_SH_BOOTSTRAP,
                "seele-stock-check",
                _STOCK_COMPAT_PY_SCRIPT,
                cli_target,
                "1" if (force or attempt > 1) else "0",
            ]
            try:
                exec_res = await self._env.exec(argv, timeout=timeout)
            except (EnvError, OSError) as exc:
                parsed = SeeleBuildResult(
                    status="failed",
                    error_kind="infra",
                    error=f"seele stock check unavailable ({type(exc).__name__})",
                    attempts=attempt,
                )
            else:
                if exec_res.returncode == _STOCK_UNSUPPORTED_RC:
                    if allow_fallback:
                        return None
                    return SeeleBuildResult(
                        status="failed",
                        error_kind="infra",
                        retryable=False,
                        error=(
                            exec_res.stderr.strip()
                            or "scheme_c_v3 stock check unsupported by runtime"
                        ),
                        attempts=attempt,
                    )
                parsed = self._parse_build_output(
                    exec_res.returncode,
                    exec_res.stdout,
                    exec_res.stderr,
                    attempt=attempt,
                )
            if stage_dir is not None and not parsed.has_infra_fault:
                parsed = self._strip_stage_prefix(parsed, stage_dir)
            if scope_path is not None and not parsed.has_infra_fault:
                parsed = self._scope_project_build(parsed, scope_path, required_paths)
            elif (
                scope_path is None
                and parsed.status == "ok"
                and cli_target.endswith(".lean")
                and not parsed.covers_single_file(cli_target)
            ):
                return SeeleBuildResult(
                    status="failed",
                    error_kind="infra",
                    error="seele stock check did not return a verdict for the requested file",
                    attempts=attempt,
                )
            if (
                not parsed.has_infra_fault
                or parsed.retryable is False
                or attempt == self.max_infra_retries
            ):
                return parsed
            if self.retry_delay_seconds > 0:
                await asyncio.sleep(self.retry_delay_seconds * 2 ** (attempt - 1))
        raise AssertionError("empty stock check attempt budget")

    async def _run_stock_compat_check(
        self,
        path: str,
        *,
        use_project_root: bool,
        required_paths: tuple[str, ...],
        lake_cfg: dict[str, Any] | None,
        raw_toolchain: str | None,
        target_src: str | None,
        force: bool,
        timeout: float,
    ) -> SeeleBuildResult | None:
        norm_path = path.strip().removeprefix("./")
        if not use_project_root:
            return await self._exec_stock_compat_with_retries(
                path, force=force, timeout=timeout
            )

        # Stage an isolated Lake directory without `Challenge.lean` so template `sorry`
        # holes in `Challenge.lean` never trigger Scheme C batch rollback on `.`.
        if (
            lake_cfg is not None
            and raw_toolchain is not None
            and target_src is not None
            and norm_path.endswith(".lean")
            and norm_path != "Challenge.lean"
        ):
            stage_dir = await self._stage_isolated_lake_module(
                norm_path,
                lake_cfg=lake_cfg,
                raw_toolchain=raw_toolchain,
                target_src=target_src,
                required_paths=required_paths,
                include_solution=(norm_path == "Submission.lean"),
            )
            if stage_dir is not None:
                try:
                    return await self._exec_stock_compat_with_retries(
                        stage_dir,
                        force=force,
                        timeout=timeout,
                        scope_path=norm_path,
                        required_paths=required_paths,
                        stage_dir=stage_dir,
                    )
                finally:
                    with suppress(Exception):
                        await self._env.exec(["rm", "-rf", "--", stage_dir])

        return await self._exec_stock_compat_with_retries(
            ".",
            force=force,
            timeout=timeout,
            scope_path=norm_path,
            required_paths=required_paths,
        )

    async def build(
        self,
        path: str,
        *,
        force: bool = False,
        required_paths: tuple[str, ...] = (),
        timeout: float = 600.0,
    ) -> SeeleBuildResult:
        """Run ``seele build [--force] --json <path>`` with automatic ``infra`` fault retries."""
        norm_path = path.strip().removeprefix("./")
        use_project_root = (
            bool(norm_path) and norm_path != "." and await self._detect_lake_project()
        )
        if not use_project_root and (required_paths or norm_path == "Submission.lean"):
            return SeeleBuildResult(
                status="failed",
                error_kind="infra",
                retryable=False,
                error="submission verification needs the frozen Lake project",
            )
        if not use_project_root:
            primary = await self._exec_build_with_retries(
                path, force=force, timeout=timeout
            )
            if (
                primary.is_clean_kernel_proof
                and self.effective_stock_compat == "scheme_c_v3"
            ):
                stock_res = await self._run_stock_compat_check(
                    path,
                    use_project_root=False,
                    required_paths=(),
                    lake_cfg=None,
                    raw_toolchain=None,
                    target_src=None,
                    force=force,
                    timeout=timeout,
                )
                if stock_res is not None and not stock_res.is_clean_kernel_proof:
                    return stock_res
            return primary

        lake_cfg: dict[str, Any] | None = None
        raw_toolchain: str | None = None
        target_src: str | None = None
        if norm_path.endswith(".lean"):
            raw_lakefile = await self._read_env_text("lakefile.toml")
            raw_toolchain = await self._read_env_text("lean-toolchain")
            target_src = await self._read_env_text(norm_path)
            if raw_lakefile is not None:
                with suppress(ValueError):
                    loaded = tomllib.loads(raw_lakefile)
                    if isinstance(loaded, dict):
                        lake_cfg = loaded

        # Fast-path for un-imported helper modules (e.g. direct `client.build("Submission/Helper.lean")`
        # before `Submission.lean` imports it): stage an isolated Lake build targeting just
        # `norm_path` + its transitive dependencies.
        if (
            lake_cfg is not None
            and raw_toolchain is not None
            and target_src is not None
            and norm_path
            not in (
                "Submission.lean",
                "Challenge.lean",
                "Solution.lean",
                "WorkspaceTest.lean",
            )
            and not await self._is_module_reachable_from_default_targets(
                lake_cfg, norm_path
            )
        ):
            stage_dir = await self._stage_isolated_lake_module(
                norm_path,
                lake_cfg=lake_cfg,
                raw_toolchain=raw_toolchain,
                target_src=target_src,
                required_paths=required_paths,
            )
            if stage_dir is not None:
                try:
                    staged_res = await self._exec_build_with_retries(
                        stage_dir,
                        force=force,
                        timeout=timeout,
                        scope_path=norm_path,
                        required_paths=required_paths,
                        stage_dir=stage_dir,
                    )
                    if (
                        staged_res.is_clean_kernel_proof
                        and self.effective_stock_compat == "scheme_c_v3"
                    ):
                        stock_res = await self._exec_stock_compat_with_retries(
                            stage_dir,
                            force=force,
                            timeout=timeout,
                            scope_path=norm_path,
                            required_paths=required_paths,
                            stage_dir=stage_dir,
                        )
                        if (
                            stock_res is not None
                            and not stock_res.is_clean_kernel_proof
                        ):
                            return stock_res
                    return staged_res
                finally:
                    with suppress(Exception):
                        await self._env.exec(["rm", "-rf", "--", stage_dir])

        root_res = await self._exec_build_with_retries(
            ".",
            force=force,
            timeout=timeout,
            scope_path=norm_path,
            required_paths=required_paths,
        )
        if (
            root_res.is_clean_kernel_proof
            and self.effective_stock_compat == "scheme_c_v3"
        ):
            stock_res = await self._run_stock_compat_check(
                norm_path,
                use_project_root=True,
                required_paths=required_paths,
                lake_cfg=lake_cfg,
                raw_toolchain=raw_toolchain,
                target_src=target_src,
                force=force,
                timeout=timeout,
            )
            if stock_res is not None and not stock_res.is_clean_kernel_proof:
                return stock_res
        return root_res

    async def search(
        self,
        query: str,
        *,
        top_k: int = 10,
        timeout: float = 60.0,
        exclude_sources: Sequence[str] = (),
        exclude_same_problem: str = "",
    ) -> SeeleSearchResult:
        """Run ``seele search -k <k> --json -- <query>`` with optional anti-same-problem filtering."""
        want_k = max(1, top_k)
        patterns = build_excluded_sources(
            exclude_same_problem=exclude_same_problem or self.exclude_same_problem,
            exclude_sources=(*self.exclude_sources, *exclude_sources),
        )
        fetch_k = min(max(want_k * 4, want_k + 20), 100) if patterns else want_k
        argv = [
            *_env_prefix(self.endpoint, self.account),
            "seele",
            "search",
            "-k",
            str(fetch_k),
            "--json",
            "--",
            query,
        ]
        try:
            exec_res = await self._env.exec(argv, timeout=timeout)
        except (EnvError, OSError) as exc:
            return SeeleSearchResult(
                query=query, error=f"seele search unavailable ({type(exc).__name__})"
            )
        if exec_res.returncode != 0 or not exec_res.stdout.strip():
            return SeeleSearchResult(
                query=query,
                error=f"seele search returned no valid results (rc={exec_res.returncode})",
            )

        try:
            payload = _extract_json_payload(exec_res.stdout)
            raw_hits = _unwrap_search_hits(payload)
            filtered_hits = filter_excluded_search_hits(
                raw_hits,
                patterns,
                account=self.account,
            )
            hits = [
                SeeleSearchHit.model_validate(item) for item in filtered_hits[:want_k]
            ]
        except Exception as exc:
            return SeeleSearchResult(
                query=query,
                hits=[],
                error=f"failed to parse seele search JSON: {exc}",
            )

        return SeeleSearchResult(query=query, hits=hits)

    @staticmethod
    def _parse_build_output(
        returncode: int,
        stdout: str,
        stderr: str,
        *,
        attempt: int,
    ) -> SeeleBuildResult:
        # The CLI emits progress on stderr and exactly one JSON result on stdout.
        # Never promote an empty or partial response by scoping its file rows.
        try:
            payload = json.loads(stdout, object_pairs_hook=_build_object)
            result = SeeleBuildResult.model_validate(payload)
        except (ValueError, TypeError):
            return SeeleBuildResult(
                status="failed",
                error_kind="infra",
                retryable=returncode not in (2, 126, 127, 130, 143),
                error=f"missing or invalid seele build JSON (rc={returncode}): {stderr.strip()[-500:]}",
                attempts=attempt,
            )
        result.attempts = attempt
        stock = payload.get("scheme_c_results", {})
        if (
            returncode != (0 if result.status == "ok" else 1)
            or payload.get("transport_lost")
            or payload.get("error_code") not in (None, "COMPILER_ERROR")
            or result.error_kind not in (None, "verdict")
            or (result.status == "failed" and result.clean is True)
            or not isinstance(stock, dict)
            or any(
                not isinstance(row, dict)
                or "verifier_fault" in row
                or row.get("status") == "cancelled"
                for row in stock.values()
            )
            or result.has_infra_fault
        ):
            result.status = "failed"
            result.clean = False
            result.error_kind = "infra"
            result.error = result.error or "seele build transport or verifier fault"
            return result

        if result.status == "ok" and (
            not result.has_valid_verdict
            or payload.get("clean", True) is not True
            or payload.get("error_code")
            or result.error_messages
        ):
            return SeeleBuildResult(
                status="failed",
                error_kind="infra",
                retryable=False,
                error="incomplete or contradictory seele build verdict",
                attempts=attempt,
            )

        if stock:
            result = _apply_scheme_c_verdicts(result, stock)
        return result


def _extract_endpoint(stdout: str, fallback: str) -> str:
    match = _ENDPOINT_RE.search(stdout)
    return match.group(1) if match else fallback


async def _start_manager(
    env: ShellEnvMixin,
    *,
    fallback_endpoint: str,
    bind_endpoint: str | None = None,
) -> str:
    argv = ["seele", "manager", "start"]
    if bind_endpoint:
        argv.extend(["--listen", bind_endpoint])
    res = await env.exec(argv)
    return _extract_endpoint(res.stdout + "\n" + res.stderr, fallback_endpoint)


async def _start_worker(env: ShellEnvMixin, *, endpoint: str) -> None:
    await env.exec(["seele", "worker", "start", "--join", endpoint])


async def _stop_role(env: ShellEnvMixin, role: Literal["manager", "worker"]) -> None:
    with suppress(Exception):
        await env.exec(["seele", role, "stop"])


async def _enter_tier1_endpoint(spec: str, stack: AsyncExitStack) -> tuple[str, bool]:
    """Resolve Tier-1 endpoint specs including ``@service:<name>`` and ``@<file>``."""
    raw = spec.strip()
    service_name = _parse_service_spec(raw)
    if service_name is not None:
        try:
            from hmzprover.seele_service.client import (  # type: ignore[import-not-found]
                SeeleServiceSession,
            )
        except ImportError as exc:
            raise RuntimeError(
                "@service requires the authenticated HMZProver bridge and lease"
            ) from exc

        svc_session = await stack.enter_async_context(SeeleServiceSession(service_name))
        return str(svc_session.endpoint), True

    if raw.startswith("@"):
        ep_path = Path(raw[1:]).expanduser()
        lines = [
            ln.strip()
            for ln in ep_path.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        if not lines:
            raise ValueError(f"Seele endpoint file is empty: {ep_path}")
        return lines[0], False

    return raw, False


@asynccontextmanager
async def open_seele(
    workspace: ShellEnvMixin,
    *,
    seele_env: ShellEnvMixin | None = None,
    seele_pool: EnvPool[Any] | None = None,
    seele_endpoint: str | None = None,
    seele_account: str | None = None,
    seele_workers: int = 1,
    max_infra_retries: int = 3,
    retry_delay_seconds: float = 0.25,
    exclude_sources: tuple[str, ...] = (),
    exclude_same_problem: str = "",
    stock_compat: StockCompatMode = "auto",
) -> AsyncIterator[SeeleClient]:
    """Bootstrap or connect to Seele using the 4-tier zero-config lifecycle.

    - Tier 1: Existing ``seele_endpoint`` or ``SEELE_ENDPOINT`` env var
      (including ``@service:<name>`` shared-service bridges and ``@<file>``).
    - Tier 2: Multi-node ``seele_pool`` (1 manager + ``seele_workers`` workers).
    - Tier 3: Single ``seele_env`` node (manager + local worker).
    - Tier 4: Zero-config ``workspace`` ephemeral scratch using ``unix://`` socket.
    """
    account = seele_account or os.environ.get("SEELE_ACCOUNT")
    configured_endpoint = seele_endpoint or os.environ.get("SEELE_ENDPOINT")

    # Tier 1: Existing cluster (URL, @<file>, or @service:<name> LocalAuthBridge)
    if configured_endpoint:
        async with AsyncExitStack() as stack:
            resolved_endpoint, service_backed = await _enter_tier1_endpoint(
                configured_endpoint, stack
            )
            yield SeeleClient(
                workspace,
                endpoint=resolved_endpoint,
                account=account,
                tier="existing",
                max_infra_retries=max_infra_retries,
                retry_delay_seconds=retry_delay_seconds,
                exclude_sources=exclude_sources,
                exclude_same_problem=exclude_same_problem,
                stock_compat=stock_compat,
                service_backed=service_backed,
            )
        return

    # Tier 2: Multi-node EnvPool cluster
    if seele_pool is not None:
        worker_count = max(1, seele_workers)
        acquired_cms: list[Any] = []
        acquired_nodes: list[Any] = []
        try:
            mgr_cm = seele_pool.acquire()
            mgr_node = await mgr_cm.__aenter__()
            acquired_cms.append(mgr_cm)
            acquired_nodes.append(mgr_node)

            endpoint = await _start_manager(
                mgr_node, fallback_endpoint="tcp://localhost:7440"
            )

            worker_nodes: list[Any] = []
            for _ in range(worker_count):
                w_cm = seele_pool.acquire()
                w_node = await w_cm.__aenter__()
                acquired_cms.append(w_cm)
                acquired_nodes.append(w_node)
                worker_nodes.append(w_node)
                await _start_worker(w_node, endpoint=endpoint)

            yield SeeleClient(
                workspace,
                endpoint=endpoint,
                account=account,
                tier="pool",
                max_infra_retries=max_infra_retries,
                retry_delay_seconds=retry_delay_seconds,
                exclude_sources=exclude_sources,
                exclude_same_problem=exclude_same_problem,
                stock_compat=stock_compat,
            )
        finally:
            for node in reversed(acquired_nodes[1:]):
                await _stop_role(node, "worker")
            if acquired_nodes:
                await _stop_role(acquired_nodes[0], "manager")
            for cm in reversed(acquired_cms):
                with suppress(Exception):
                    await cm.__aexit__(None, None, None)
        return

    # Tier 3: Single dedicated SeeleNode
    if seele_env is not None:
        endpoint = await _start_manager(
            seele_env, fallback_endpoint="tcp://localhost:7440"
        )
        await _start_worker(seele_env, endpoint=endpoint)
        try:
            yield SeeleClient(
                seele_env,
                endpoint=endpoint,
                account=account,
                tier="node",
                max_infra_retries=max_infra_retries,
                retry_delay_seconds=retry_delay_seconds,
                exclude_sources=exclude_sources,
                exclude_same_problem=exclude_same_problem,
                stock_compat=stock_compat,
            )
        finally:
            await _stop_role(seele_env, "worker")
            await _stop_role(seele_env, "manager")
        return

    # Tier 4: Zero-config LocalEnv ephemeral scratch
    scratch_cm: Any = None
    scratch_env: Any = workspace
    ws_workdir = getattr(workspace, "workdir", None)
    base_dir = os.path.abspath(str(ws_workdir)) if ws_workdir else os.getcwd()
    sock_endpoint = f"unix://{base_dir}/.seele/seele.sock"
    if callable(getattr(workspace, "derive_scratch", None)):
        scratch_cm = workspace.derive_scratch("seele")
        scratch_env = await scratch_cm.__aenter__()
        scratch_workdir = getattr(scratch_env, "workdir", None)
        if scratch_workdir:
            abs_scratch = os.path.abspath(str(scratch_workdir))
            sock_endpoint = f"unix://{abs_scratch}/seele.sock"

    try:
        endpoint = await _start_manager(
            scratch_env,
            fallback_endpoint=sock_endpoint,
            bind_endpoint=sock_endpoint,
        )
        await _start_worker(scratch_env, endpoint=endpoint)
        try:
            yield SeeleClient(
                workspace,
                endpoint=endpoint,
                account=account,
                tier="local",
                max_infra_retries=max_infra_retries,
                retry_delay_seconds=retry_delay_seconds,
                exclude_sources=exclude_sources,
                exclude_same_problem=exclude_same_problem,
                stock_compat=stock_compat,
            )
        finally:
            await _stop_role(scratch_env, "worker")
            await _stop_role(scratch_env, "manager")
    finally:
        if scratch_cm is not None:
            with suppress(Exception):
                await scratch_cm.__aexit__(None, None, None)
