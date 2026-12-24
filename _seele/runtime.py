"""Zero-config 4-tier Seele lifecycle manager and standard CLI client.

Interacts with Seele strictly via its standard CLI protocol:
- ``seele manager start``
- ``seele worker start --join <endpoint>``
- ``seele build [--force] --json <PATH>``
- ``seele search [-k N] --json [--] <QUERY>``
- Environment variables: ``SEELE_ENDPOINT``, ``SEELE_ACCOUNT``
"""

from __future__ import annotations

import asyncio
import json
import os
import re
from collections.abc import AsyncIterator
from contextlib import AsyncExitStack, asynccontextmanager, suppress
from pathlib import Path
from typing import Any, Literal

from hmz.flows import EnvFileNotFound, EnvPool, ShellEnvMixin
from pydantic import BaseModel, Field, model_validator

STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

SeeleTier = Literal["existing", "pool", "node", "local"]

_SORRY_RE = re.compile(
    r"\b(?:declaration uses [`']sorry[`']|sorry|admit)\b",
    re.IGNORECASE,
)
_AXIOM_RE = re.compile(
    r"depends on (?:non-standard )?axioms?(?: that are not allowed)?:\s*\[?([A-Za-z0-9_.,\s']+)\]?",
    re.IGNORECASE,
)
_ENDPOINT_RE = re.compile(r"((?:tcp|unix)://[^\s\"']+)")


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
    clean: bool | None = None
    error_kind: str | None = None


class SeeleBuildResult(BaseModel):
    """Structured result of ``seele build [--force] --json <PATH>``."""

    status: Literal["ok", "failed"]
    modules: list[SeeleModuleResult] = Field(default_factory=list)
    files: list[SeeleFileStatus] = Field(default_factory=list)
    error: str | None = None
    error_kind: str | None = None
    attempts: int = 1

    @property
    def all_messages(self) -> list[SeeleMessage]:
        return [msg for mod in self.modules for msg in mod.messages]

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
            self.status == "ok"
            and not self.has_infra_fault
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
            merged["source"] = "mathlib"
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


class SeeleClient:
    """Async wrapper over the standard ``seele`` CLI (`build` and `search`)."""

    def __init__(
        self,
        env: ShellEnvMixin,
        *,
        endpoint: str,
        account: str | None = None,
        tier: SeeleTier = "local",
        max_infra_retries: int = 3,
        retry_delay_seconds: float = 0.25,
    ) -> None:
        self._env = env
        self.endpoint = endpoint
        self.account = account
        self.tier: SeeleTier = tier
        self.max_infra_retries = max(1, max_infra_retries)
        self.retry_delay_seconds = max(0.0, retry_delay_seconds)
        self._is_lake_project: bool | None = None

    def shell_env_assignment(self) -> str:
        """Return ``SEELE_ENDPOINT=... [SEELE_ACCOUNT=...]`` for agent shell prompts."""
        parts = [f"SEELE_ENDPOINT={self.endpoint}"]
        if self.account:
            parts.append(f"SEELE_ACCOUNT={self.account}")
        return " ".join(parts)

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
    def _scope_project_build(
        parsed: SeeleBuildResult, requested_path: str
    ) -> SeeleBuildResult:
        """Scope a split Lake project build (``seele build .``) to ``requested_path``."""
        norm_path = requested_path.strip().lstrip("./")
        if (
            not norm_path
            or norm_path == "."
            or parsed.has_infra_fault
            or not parsed.files
        ):
            return parsed

        files_by_name = {f.file.lstrip("./"): f for f in parsed.files}
        if norm_path not in files_by_name:
            return parsed

        required_files = [norm_path]
        if norm_path == "Submission.lean" and "Solution.lean" in files_by_name:
            required_files.append("Solution.lean")

        all_required_ok = all(
            files_by_name[f].status == "ok" and files_by_name[f].clean is not False
            for f in required_files
        )
        scoped_files = [files_by_name[f] for f in required_files]

        if all_required_ok:
            allowed_files = set(required_files)
            if norm_path == "Submission.lean":
                allowed_files.update(
                    f for f in files_by_name if f.startswith("Submission/")
                )
            clean_modules: list[SeeleModuleResult] = []
            for mod in parsed.modules:
                if mod.state not in ("built", "cached"):
                    continue
                scoped_msgs = [
                    msg
                    for msg in mod.messages
                    if not msg.file or msg.file.lstrip("./") in allowed_files
                ]
                clean_modules.append(mod.model_copy(update={"messages": scoped_msgs}))
            return parsed.model_copy(
                update={
                    "status": "ok",
                    "modules": clean_modules,
                    "files": scoped_files,
                    "error": None,
                    "error_kind": None,
                }
            )

        # Exclude unrelated frozen template `Challenge.lean` diagnostics unless requested directly.
        filtered_modules: list[SeeleModuleResult] = []
        for mod in parsed.modules:
            if norm_path != "Challenge.lean" and mod.name == "Challenge":
                continue
            msgs = [
                msg
                for msg in mod.messages
                if norm_path == "Challenge.lean"
                or msg.file.lstrip("./") != "Challenge.lean"
            ]
            if msgs != mod.messages:
                filtered_modules.append(mod.model_copy(update={"messages": msgs}))
            else:
                filtered_modules.append(mod)

        return parsed.model_copy(
            update={
                "status": "failed",
                "modules": filtered_modules,
                "files": scoped_files,
            }
        )

    async def build(
        self,
        path: str,
        *,
        force: bool = False,
        timeout: float = 600.0,
    ) -> SeeleBuildResult:
        """Run ``seele build [--force] --json <path>`` with automatic ``infra`` fault retries."""
        use_project_root = path != "." and await self._detect_lake_project()
        cli_target = "." if use_project_root else path

        argv = [*_env_prefix(self.endpoint, self.account), "seele", "build"]
        if force:
            argv.append("--force")
        argv.extend(["--json", cli_target])

        last_result: SeeleBuildResult | None = None
        for attempt in range(1, self.max_infra_retries + 1):
            exec_res = await self._env.exec(argv, timeout=timeout)
            parsed = self._parse_build_output(
                exec_res.returncode, exec_res.stdout, exec_res.stderr, attempt=attempt
            )
            if use_project_root:
                parsed = self._scope_project_build(parsed, path)
            last_result = parsed
            if not parsed.has_infra_fault:
                return parsed
            if attempt < self.max_infra_retries and self.retry_delay_seconds > 0:
                await asyncio.sleep(self.retry_delay_seconds)

        assert last_result is not None
        return last_result

    async def search(
        self,
        query: str,
        *,
        top_k: int = 10,
        timeout: float = 60.0,
    ) -> SeeleSearchResult:
        """Run ``seele search -k <top_k> --json -- <query>`` across mathlib and library."""
        argv = [
            *_env_prefix(self.endpoint, self.account),
            "seele",
            "search",
            "-k",
            str(top_k),
            "--json",
            "--",
            query,
        ]
        exec_res = await self._env.exec(argv, timeout=timeout)
        if not exec_res.stdout.strip():
            err = (
                exec_res.stderr.strip()
                or f"seele search exited with {exec_res.returncode}"
            )
            return SeeleSearchResult(
                query=query, hits=[], error=err if exec_res.returncode != 0 else None
            )

        try:
            payload = _extract_json_payload(exec_res.stdout)
            raw_hits = _unwrap_search_hits(payload)
            hits = [SeeleSearchHit.model_validate(item) for item in raw_hits]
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
        if stdout.strip():
            try:
                payload = _extract_json_payload(stdout)
                if isinstance(payload, dict):
                    result = SeeleBuildResult.model_validate(payload)
                    return result.model_copy(update={"attempts": attempt})
            except Exception as exc:
                return SeeleBuildResult(
                    status="failed",
                    error=f"invalid seele build JSON (rc={returncode}): {exc}; stderr={stderr.strip()}",
                    attempts=attempt,
                )

        if returncode == 0:
            return SeeleBuildResult(status="ok", attempts=attempt)
        return SeeleBuildResult(
            status="failed",
            error=stderr.strip() or f"seele build failed with exit code {returncode}",
            attempts=attempt,
        )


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


async def _enter_tier1_endpoint(spec: str, stack: AsyncExitStack) -> str:
    """Resolve Tier-1 endpoint specs including ``@service:<name>`` and ``@<file>``."""
    raw = spec.strip()
    service_name = _parse_service_spec(raw)
    if service_name is not None:
        try:
            from hmzprover.seele_service.client import (  # type: ignore[import-not-found]
                SeeleServiceSession,
            )
        except ImportError:
            state_root = Path(
                os.environ.get("HMZPROVER_SEELE_STATE_DIR")
                or "~/.local/state/hmzprover/seele-services"
            ).expanduser()
            svc_file = state_root / service_name / "service.json"
            if not svc_file.is_file():
                raise RuntimeError(
                    f"Seele service {service_name!r} is not published at {svc_file}"
                ) from None
            record = json.loads(svc_file.read_text(encoding="utf-8"))
            endpoint = str(
                record.get("endpoint") or record.get("endpoint_url") or ""
            ).strip()
            if not endpoint:
                raise RuntimeError(
                    f"Seele service {service_name!r} record has no endpoint"
                ) from None
            return endpoint

        svc_session = await stack.enter_async_context(SeeleServiceSession(service_name))
        return str(svc_session.endpoint)

    if raw.startswith("@"):
        ep_path = Path(raw[1:]).expanduser()
        lines = [
            ln.strip()
            for ln in ep_path.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        if not lines:
            raise ValueError(f"Seele endpoint file is empty: {ep_path}")
        return lines[0]

    return raw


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
            resolved_endpoint = await _enter_tier1_endpoint(configured_endpoint, stack)
            yield SeeleClient(
                workspace,
                endpoint=resolved_endpoint,
                account=account,
                tier="existing",
                max_infra_retries=max_infra_retries,
                retry_delay_seconds=retry_delay_seconds,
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
                mgr_node, fallback_endpoint="tcp://127.0.0.1:7440"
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
            seele_env, fallback_endpoint="tcp://127.0.0.1:7440"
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
            )
        finally:
            await _stop_role(scratch_env, "worker")
            await _stop_role(scratch_env, "manager")
    finally:
        if scratch_cm is not None:
            with suppress(Exception):
                await scratch_cm.__aexit__(None, None, None)
