"""MerLean 2.0 (Lite, Heavy, Prove, Formalize, Translate, Paper Writing) as Humanize flows backed by Seele.

Six public entries declared in ``hmz.toml``:

- ``lite``: NL-first exploration, route scouting, adversarial skeptic debate, and
  targeted Seele Lean certificates up to ``SILVER`` (structurally cannot record ``GOLD``).
- ``heavy``: Full MerLean 2.0 auto-research — Phase A faithful formalization & target
  freeze, Phase B multi-route portfolio racing, READY-node parallel ``compile-fix``,
  read-only ``explore`` scout, cold-start ``auditor`` gates, and ``GOLD`` completion gate.
- ``prove``: Fill ``sorry``/``admit`` obligations in existing Lean 4 files while
  preserving anchored theorem signatures and strict axiom policy.
- ``formalize``: Extract a supplied NL proof or paper into ``PlanStore`` and close the
  full dependency cone to ``GOLD``.
- ``translate``: Statement-only Lean 4 translation with back-translation & vacuity
  auditing (explicitly unproved, ``UNGRADED``).
- ``paper_writing``: Isolated manuscript composition, ``-vN`` refinement, and
  read-only audit preserving recorded research grades and declared conditions.
"""

from __future__ import annotations

import json
from collections.abc import Sequence
from pathlib import Path
from typing import Any, Literal, Self

from hmz.flows import (
    Access,
    Agent,
    AgentCollection,
    ComputeEnvMixin,
    Env,
    EnvCollection,
    EnvPool,
    EnvPoolCollection,
    FilesEnvMixin,
    FlowContext,
    FlowParams,
    ImageEnvMixin,
    LocalEnv,
    Permission,
    Rule,
    ScratchDirEnvMixin,
    ShellEnvMixin,
    allow,
    deny,
    flow,
    read_only,
)
from pydantic import Field, field_validator

from _seele.runtime import StockCompatMode, open_seele
from _workflows.heavy import (
    DEFAULT_HEAVY_ANGLES,
    run_auto_research,
    run_formalize,
    run_prove,
    run_translate,
)
from _workflows.lite import DEFAULT_LITE_ANGLES, run_lite
from _workflows.paper_writing import PaperMode, run_paper_writing
from _workflows.prover_tools import LEAN_BUILD_CLI

# ---------------------------------------------------------------------------
# Environments & Pools (4-tier zero-config Seele lifecycle)
# ---------------------------------------------------------------------------


class Workspace(LocalEnv, ShellEnvMixin, FilesEnvMixin, ScratchDirEnvMixin):
    """Local project workspace with shell, file, and scratch-directory capabilities."""


class SeeleNode(Env, ShellEnvMixin, FilesEnvMixin, ImageEnvMixin, ComputeEnvMixin):
    """Dedicated compute node running a Seele manager and/or worker."""


class SeelePool(EnvPool[SeeleNode]):
    """Multi-node compute pool for distributed Seele clusters (e.g. Slurm/Docker)."""


class MerLeanEnvs(EnvCollection):
    """Workspace plus optional single dedicated Seele node."""

    workspace: Workspace
    seele: SeeleNode | None = None


class MerLeanPools(EnvPoolCollection):
    """Optional multi-node Seele compute pool."""

    seele_pool: SeelePool | None = None


class PaperEnvs(EnvCollection):
    """Workspace for isolated paper-writing runs."""

    workspace: Workspace


# ---------------------------------------------------------------------------
# Role Agents (strict permission & skill boundaries; online/WebSearch ON)
# ---------------------------------------------------------------------------


def _normalize_deny_rule_path(raw: str) -> str:
    """Normalize ``raw`` into a valid ``hmz.flows.Rule`` path (``/abs``, ``~/...``, or ``./...``)."""
    text = raw.strip()
    if not text:
        return ""
    parts = text.split("/")
    if ".." in parts:
        return str(Path(text).expanduser().resolve())
    if text in ("/", "~", ".") or text.startswith(("/", "~/", "./")):
        return text
    return f"./{text}"


def permission_with_deny_paths(
    *,
    preset: str = "workspace-write",
    deny_paths: Sequence[str] = (),
    network: bool = True,
) -> Permission:
    """Build a ``Permission`` keeping ``network=True`` (`WebSearch` ON) while hiding ``deny_paths``."""
    clean_denies = tuple(
        dict.fromkeys(
            norm
            for p in deny_paths
            if isinstance(p, str) and (norm := _normalize_deny_rule_path(p))
        )
    )
    if not clean_denies:
        return Permission(preset=preset, network=network)
    host_denies = tuple(
        deny(p) for p in clean_denies if not (p == "." or p.startswith("./"))
    )
    workspace_denies = tuple(
        deny(p) for p in clean_denies if p == "." or p.startswith("./")
    )
    work_anchor = (read_only("."),) if preset == "read-only" else (allow("."),)
    return Permission(
        preset=preset,
        network=network,
        granular=(*host_denies, *work_anchor, *workspace_denies),
    )


def extract_deny_paths(permission: Permission | None) -> tuple[str, ...]:
    """Return all ``deny(...)`` paths declared in ``permission.granular``."""
    if permission is None:
        return ()
    return tuple(
        dict.fromkeys(
            rule.path
            for rule in permission.granular
            if isinstance(rule, Rule) and rule.access == Access.NONE and rule.path
        )
    )


def narrow_agent_deny_paths[TAgent: Agent](
    agent: TAgent,
    deny_paths: Sequence[str] = (),
) -> TAgent:
    """Narrow ``agent`` to hide ``deny_paths`` while preserving its preset and ``network=True``."""
    grant = getattr(agent, "grant", None)
    base_perm = getattr(grant, "permission", None)
    if not isinstance(base_perm, Permission):
        base_perm = getattr(
            agent,
            "_permission",
            Permission(preset="workspace-write", network=True),
        )
    inherited = extract_deny_paths(base_perm)
    merged_denies = tuple(
        dict.fromkeys(
            norm
            for p in (*inherited, *deny_paths)
            if isinstance(p, str) and (norm := _normalize_deny_rule_path(p))
        )
    )
    if not merged_denies or merged_denies == inherited:
        return agent
    narrowed = permission_with_deny_paths(
        preset=base_perm.preset,
        deny_paths=merged_denies,
        network=base_perm.network,
    )
    return agent.derive(permission=narrowed)


class _DenyPathsAgentMixin:
    """Role helpers exposing ``deny_paths`` and ``with_deny_paths`` without extra role fields."""

    _permission: Permission

    @property
    def deny_paths(self) -> tuple[str, ...]:
        grant = getattr(self, "grant", None)
        perm = getattr(grant, "permission", None)
        return extract_deny_paths(
            perm if isinstance(perm, Permission) else getattr(self, "_permission", None)
        )

    @classmethod
    def permission_for(cls, *, deny_paths: Sequence[str] = ()) -> Permission:
        base = getattr(
            cls,
            "_permission",
            Permission(preset="workspace-write", network=True),
        )
        return permission_with_deny_paths(
            preset=base.preset or "workspace-write",
            deny_paths=(*extract_deny_paths(base), *deny_paths),
            network=bool(base.network),
        )

    @classmethod
    def with_deny_paths(cls, *deny_paths: str) -> type[Self]:
        perm = cls.permission_for(deny_paths=deny_paths)
        return type(cls.__name__, (cls,), {"_permission": perm})


class Planner(_DenyPathsAgentMixin, Agent):
    """Plans proof DAGs and drafts natural-language proofs; never records GOLD."""

    _permission = Permission(preset="workspace-write", network=True)
    _skills = ("nl-prover", "route-scout")


class Prover(_DenyPathsAgentMixin, Agent):
    """Runs compile-fix on assigned Lean 4 files backed by Seele + scheme_c_v3 build/search."""

    _permission = Permission(preset="workspace-write", network=True)
    _skills = ("compile-fix",)
    _clis = (LEAN_BUILD_CLI,)


class Explorer(_DenyPathsAgentMixin, Agent):
    """Read-only research scout for literature, Mathlib search, and route pitching."""

    _permission = Permission(preset="read-only", network=True)
    _skills = ("explore", "route-scout")


class Auditor(_DenyPathsAgentMixin, Agent):
    """Cold-start read-only referee for Faithfulness, Math, Decomposition, and Skeptic checks."""

    _permission = Permission(preset="read-only", network=True)
    _skills = ("skeptic",)


class Writer(_DenyPathsAgentMixin, Agent):
    """Isolated manuscript author; narrowed to read-only in audit mode."""

    _permission = Permission(preset="workspace-write", network=True)
    _skills = ("paper-writing",)


class LiteAgents(AgentCollection):
    """Agents for ``merlean_flow:lite`` (optional ``prover`` for SILVER certificates)."""

    planner: Planner
    explorer: Explorer
    auditor: Auditor
    prover: Prover | None = None


class HeavyAgents(AgentCollection):
    """Agents for ``merlean_flow:heavy`` and ``merlean_flow:formalize``."""

    planner: Planner
    prover: Prover
    explorer: Explorer
    auditor: Auditor


class ProveAgents(AgentCollection):
    """Agents for ``merlean_flow:prove``."""

    prover: Prover
    explorer: Explorer
    auditor: Auditor


class TranslateAgents(AgentCollection):
    """Agents for ``merlean_flow:translate``."""

    planner: Planner
    auditor: Auditor


class PaperWritingAgents(AgentCollection):
    """Isolated writer agent for ``merlean_flow:paper_writing``."""

    writer: Writer


# ---------------------------------------------------------------------------
# Parameters
# ---------------------------------------------------------------------------


def _parse_tuple_of_strings(value: Any) -> tuple[str, ...]:
    if isinstance(value, tuple):
        return tuple(str(v).strip() for v in value if str(v).strip())
    if isinstance(value, list):
        return tuple(str(v).strip() for v in value if str(v).strip())
    if isinstance(value, str):
        raw = value.strip()
        if not raw:
            return ()
        if raw.startswith("["):
            parsed = json.loads(raw)
            if isinstance(parsed, list):
                return tuple(str(v).strip() for v in parsed if str(v).strip())
        return tuple(part.strip() for part in raw.split(",") if part.strip())
    raise ValueError(
        f"expected sequence or comma-separated string, got {type(value).__name__}"
    )


class _SeeleParams(FlowParams):
    """Shared zero-config Seele connection, cluster sizing, and benchmark guard parameters."""

    seele_endpoint: str | None = Field(
        default=None,
        description="Existing Seele manager endpoint (Tier 1). Overrides local/pool bootstrap.",
        json_schema_extra={"section": "Seele"},
    )
    seele_account: str | None = Field(
        default=None,
        description="Account identifier passed via SEELE_ACCOUNT for scoped search/caching.",
        json_schema_extra={"section": "Seele"},
    )
    seele_workers: int = Field(
        default=1,
        ge=1,
        le=64,
        description="Number of worker nodes to acquire when running on a multi-node seele_pool (Tier 2).",
        json_schema_extra={"section": "Seele"},
    )
    max_infra_retries: int = Field(
        default=3,
        ge=1,
        le=10,
        description="Automatic retries when seele build reports a transient module infra fault.",
        json_schema_extra={"section": "Seele"},
    )
    exclude_sources: tuple[str, ...] = Field(
        default=(),
        description="Optional Seele search corpus/source patterns to exclude while keeping WebSearch ON.",
        json_schema_extra={"section": "Seele"},
    )
    exclude_same_problem: str = Field(
        default="",
        description="Optional problem identifier whose same-problem Lean hits are filtered from seele search.",
        json_schema_extra={"section": "Seele"},
    )
    stock_compat: StockCompatMode = Field(
        default="auto",
        description="Diagnostic compatibility mode ('auto', 'scheme_c_v3', or 'off'). Proof acceptance always requires native Scheme C and Stock Lean.",
        json_schema_extra={"section": "Seele"},
    )
    deny_paths: tuple[str, ...] = Field(
        default=(),
        description="Optional sibling host directories denied in agent permissions while keeping WebSearch ON.",
        json_schema_extra={"section": "Security"},
    )

    @field_validator("exclude_sources", "deny_paths", mode="before")
    @classmethod
    def _validate_guard_tuples(cls, v: Any) -> tuple[str, ...]:
        return _parse_tuple_of_strings(v)


class LiteParams(_SeeleParams):
    """Parameters for ``merlean_flow:lite``."""

    angles: tuple[str, ...] = Field(
        default=DEFAULT_LITE_ANGLES,
        description="Strategic angles for parallel route scouting.",
    )
    max_debate_rounds: int = Field(
        default=3,
        ge=1,
        le=12,
        description="Maximum NL-prover vs. skeptic debate rounds.",
    )
    certificate_file: str = Field(
        default="MerLean/Certificate.lean",
        description="Target Lean 4 file for optional SILVER Seele certificate.",
    )
    enable_seele_certificate: bool = Field(
        default=True,
        description="Attempt a targeted Seele Lean 4 certificate after skeptic clearance (up to SILVER).",
    )

    @field_validator("angles", mode="before")
    @classmethod
    def _validate_angles(cls, v: Any) -> tuple[str, ...]:
        parsed = _parse_tuple_of_strings(v)
        return parsed or DEFAULT_LITE_ANGLES


class HeavyParams(_SeeleParams):
    """Parameters for ``merlean_flow:heavy``."""

    angles: tuple[str, ...] = Field(
        default=DEFAULT_HEAVY_ANGLES,
        description="Strategic angles for Phase B multi-route portfolio scouting.",
    )
    target_files: tuple[str, ...] = Field(
        default=(),
        description="Optional existing Lean 4 target files whose theorem signatures must be preserved.",
    )
    max_parallel_routes: int = Field(
        default=3,
        ge=1,
        le=16,
        description="Concurrency bound for parallel route scouting.",
    )
    max_parallel_nodes: int = Field(
        default=8,
        ge=1,
        le=64,
        description="Concurrency bound for parallel READY-node compile-fix workers.",
    )
    max_compile_attempts: int = Field(
        default=6,
        ge=1,
        le=20,
        description="Compile-fix attempts per node before recording a failure.",
    )

    @field_validator("angles", mode="before")
    @classmethod
    def _validate_angles(cls, v: Any) -> tuple[str, ...]:
        parsed = _parse_tuple_of_strings(v)
        return parsed or DEFAULT_HEAVY_ANGLES

    @field_validator("target_files", mode="before")
    @classmethod
    def _validate_target_files(cls, v: Any) -> tuple[str, ...]:
        return _parse_tuple_of_strings(v)


class FormalizeParams(_SeeleParams):
    """Parameters for ``merlean_flow:formalize``."""

    max_parallel_nodes: int = Field(
        default=8,
        ge=1,
        le=64,
        description="Concurrency bound for parallel READY-node compile-fix workers.",
    )
    max_compile_attempts: int = Field(
        default=6,
        ge=1,
        le=20,
        description="Compile-fix attempts per node before recording a failure.",
    )


class ProveParams(_SeeleParams):
    """Parameters for ``merlean_flow:prove``."""

    target_files: tuple[str, ...] = Field(
        default=("MerLean/Target.lean",),
        description="Existing Lean 4 file paths containing sorry/admit obligations to prove.",
    )
    max_parallel_nodes: int = Field(
        default=8,
        ge=1,
        le=64,
        description="Concurrency bound for parallel file compile-fix workers.",
    )
    max_compile_attempts: int = Field(
        default=6,
        ge=1,
        le=20,
        description="Compile-fix attempts per declaration before recording a failure.",
    )

    @field_validator("target_files", mode="before")
    @classmethod
    def _validate_target_files(cls, v: Any) -> tuple[str, ...]:
        parsed = _parse_tuple_of_strings(v)
        if not parsed:
            raise ValueError("target_files must contain at least one Lean file path")
        return parsed


class TranslateParams(_SeeleParams):
    """Parameters for ``merlean_flow:translate``."""

    output_file: str = Field(
        default="MerLean/Statement.lean",
        description="Target Lean 4 file for the statement-only translation.",
    )


class PaperWritingParams(FlowParams):
    """Parameters for ``merlean_flow:paper_writing``."""

    mode: PaperMode = Field(
        default="compose",
        description="Paper-writing mode: 'compose', 'refine' (-vN), or read-only 'audit'.",
    )
    output_dir: str = Field(
        default="paper",
        description="Directory under workspace where versioned manuscripts are written.",
    )
    version: int = Field(
        default=1,
        ge=1,
        le=999,
        description="Manuscript version number N for paper-vN.<ext>.",
    )
    file_ext: Literal["tex", "md"] = Field(
        default="tex",
        description="Manuscript file format ('tex' or 'md').",
    )
    deny_paths: tuple[str, ...] = Field(
        default=(),
        description="Optional sibling host directories denied in agent permissions while keeping WebSearch ON.",
    )

    @field_validator("deny_paths", mode="before")
    @classmethod
    def _validate_deny_paths(cls, v: Any) -> tuple[str, ...]:
        return _parse_tuple_of_strings(v)


# ---------------------------------------------------------------------------
# Flow Entrypoints
# ---------------------------------------------------------------------------


@flow(
    agents=LiteAgents,
    envs=MerLeanEnvs,
    pools=MerLeanPools,
    params=LiteParams,
    name="lite",
    resumable=True,
)
async def lite(
    task: str,
    *,
    agents: LiteAgents,
    envs: MerLeanEnvs,
    pools: MerLeanPools,
    params: LiteParams,
    ctx: FlowContext,
) -> dict[str, Any]:
    """MerLean Lite: NL-first exploration, skeptic debate, and optional Seele certificate up to SILVER."""
    planner = narrow_agent_deny_paths(agents["planner"], params.deny_paths)
    explorer = narrow_agent_deny_paths(agents["explorer"], params.deny_paths)
    auditor = narrow_agent_deny_paths(agents["auditor"], params.deny_paths)
    raw_prover = agents.get("prover")
    prover = (
        narrow_agent_deny_paths(raw_prover, params.deny_paths)
        if raw_prover is not None
        else None
    )
    if params.enable_seele_certificate and prover is not None:
        async with open_seele(
            envs["workspace"],
            seele_env=envs.get("seele"),
            seele_pool=pools.get("seele_pool"),
            seele_endpoint=params.seele_endpoint,
            seele_account=params.seele_account,
            seele_workers=params.seele_workers,
            max_infra_retries=params.max_infra_retries,
            exclude_sources=params.exclude_sources,
            exclude_same_problem=params.exclude_same_problem,
            stock_compat=params.stock_compat,
        ) as seele:
            return await run_lite(
                task,
                planner=planner,
                explorer=explorer,
                auditor=auditor,
                prover=prover,
                workspace=envs["workspace"],
                seele=seele,
                ctx=ctx,
                angles=params.angles,
                max_debate_rounds=params.max_debate_rounds,
                certificate_file=params.certificate_file,
                enable_seele_certificate=True,
            )

    return await run_lite(
        task,
        planner=planner,
        explorer=explorer,
        auditor=auditor,
        prover=None,
        workspace=envs["workspace"],
        seele=None,
        ctx=ctx,
        angles=params.angles,
        max_debate_rounds=params.max_debate_rounds,
        certificate_file=params.certificate_file,
        enable_seele_certificate=False,
    )


@flow(
    agents=HeavyAgents,
    envs=MerLeanEnvs,
    pools=MerLeanPools,
    params=HeavyParams,
    name="heavy",
    resumable=True,
)
async def heavy(
    task: str,
    *,
    agents: HeavyAgents,
    envs: MerLeanEnvs,
    pools: MerLeanPools,
    params: HeavyParams,
    ctx: FlowContext,
) -> dict[str, Any]:
    """MerLean Heavy auto-research: faithful formalization, target freeze, portfolio racing, and GOLD gate."""
    planner = narrow_agent_deny_paths(agents["planner"], params.deny_paths)
    prover = narrow_agent_deny_paths(agents["prover"], params.deny_paths)
    explorer = narrow_agent_deny_paths(agents["explorer"], params.deny_paths)
    auditor = narrow_agent_deny_paths(agents["auditor"], params.deny_paths)
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
        exclude_sources=params.exclude_sources,
        exclude_same_problem=params.exclude_same_problem,
        stock_compat=params.stock_compat,
    ) as seele:
        return await run_auto_research(
            task,
            planner=planner,
            prover=prover,
            explorer=explorer,
            auditor=auditor,
            workspace=envs["workspace"],
            seele=seele,
            ctx=ctx,
            angles=params.angles,
            target_files=params.target_files,
            max_parallel_routes=params.max_parallel_routes,
            max_parallel_nodes=params.max_parallel_nodes,
            max_compile_attempts=params.max_compile_attempts,
        )


@flow(
    agents=HeavyAgents,
    envs=MerLeanEnvs,
    pools=MerLeanPools,
    params=FormalizeParams,
    name="formalize",
    resumable=True,
)
async def formalize(
    task: str,
    *,
    agents: HeavyAgents,
    envs: MerLeanEnvs,
    pools: MerLeanPools,
    params: FormalizeParams,
    ctx: FlowContext,
) -> dict[str, Any]:
    """Extract a supplied NL proof/paper into PlanStore and prove the full dependency cone to GOLD."""
    planner = narrow_agent_deny_paths(agents["planner"], params.deny_paths)
    prover = narrow_agent_deny_paths(agents["prover"], params.deny_paths)
    explorer = narrow_agent_deny_paths(agents["explorer"], params.deny_paths)
    auditor = narrow_agent_deny_paths(agents["auditor"], params.deny_paths)
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
        exclude_sources=params.exclude_sources,
        exclude_same_problem=params.exclude_same_problem,
        stock_compat=params.stock_compat,
    ) as seele:
        return await run_formalize(
            task,
            planner=planner,
            prover=prover,
            explorer=explorer,
            auditor=auditor,
            workspace=envs["workspace"],
            seele=seele,
            ctx=ctx,
            max_parallel_nodes=params.max_parallel_nodes,
            max_compile_attempts=params.max_compile_attempts,
        )


@flow(
    agents=ProveAgents,
    envs=MerLeanEnvs,
    pools=MerLeanPools,
    params=ProveParams,
    name="prove",
    resumable=True,
)
async def prove(
    task: str,
    *,
    agents: ProveAgents,
    envs: MerLeanEnvs,
    pools: MerLeanPools,
    params: ProveParams,
    ctx: FlowContext,
) -> dict[str, Any]:
    """Fill sorry/admit in existing Lean 4 files while preserving anchored signatures."""
    prover = narrow_agent_deny_paths(agents["prover"], params.deny_paths)
    explorer = narrow_agent_deny_paths(agents["explorer"], params.deny_paths)
    auditor = narrow_agent_deny_paths(agents["auditor"], params.deny_paths)
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
        exclude_sources=params.exclude_sources,
        exclude_same_problem=params.exclude_same_problem,
        stock_compat=params.stock_compat,
    ) as seele:
        return await run_prove(
            task,
            prover=prover,
            explorer=explorer,
            auditor=auditor,
            workspace=envs["workspace"],
            seele=seele,
            ctx=ctx,
            target_files=params.target_files,
            max_parallel_nodes=params.max_parallel_nodes,
            max_compile_attempts=params.max_compile_attempts,
        )


@flow(
    agents=TranslateAgents,
    envs=MerLeanEnvs,
    pools=MerLeanPools,
    params=TranslateParams,
    name="translate",
    resumable=True,
)
async def translate(
    task: str,
    *,
    agents: TranslateAgents,
    envs: MerLeanEnvs,
    pools: MerLeanPools,
    params: TranslateParams,
    ctx: FlowContext,
) -> dict[str, Any]:
    """Statement-only Lean 4 translation with back-translation & vacuity check (UNGRADED)."""
    planner = narrow_agent_deny_paths(agents["planner"], params.deny_paths)
    auditor = narrow_agent_deny_paths(agents["auditor"], params.deny_paths)
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
        exclude_sources=params.exclude_sources,
        exclude_same_problem=params.exclude_same_problem,
        stock_compat=params.stock_compat,
    ) as seele:
        return await run_translate(
            task,
            planner=planner,
            auditor=auditor,
            workspace=envs["workspace"],
            seele=seele,
            ctx=ctx,
            output_file=params.output_file,
        )


@flow(
    agents=PaperWritingAgents,
    envs=PaperEnvs,
    params=PaperWritingParams,
    name="paper_writing",
    resumable=True,
)
async def paper_writing(
    task: str,
    *,
    agents: PaperWritingAgents,
    envs: PaperEnvs,
    params: PaperWritingParams,
    ctx: FlowContext,
) -> dict[str, Any]:
    """Isolated manuscript composition, -vN refinement, and read-only audit."""
    writer = narrow_agent_deny_paths(agents["writer"], params.deny_paths)
    return await run_paper_writing(
        task,
        writer=writer,
        workspace=envs["workspace"],
        ctx=ctx,
        mode=params.mode,
        output_dir=params.output_dir,
        version=params.version,
        file_ext=params.file_ext,
    )


__all__ = [
    "Auditor",
    "Explorer",
    "FormalizeParams",
    "HeavyAgents",
    "HeavyParams",
    "LiteAgents",
    "LiteParams",
    "MerLeanEnvs",
    "MerLeanPools",
    "PaperEnvs",
    "PaperWritingAgents",
    "PaperWritingParams",
    "Planner",
    "ProveAgents",
    "ProveParams",
    "Prover",
    "SeeleNode",
    "SeelePool",
    "TranslateAgents",
    "TranslateParams",
    "Workspace",
    "Writer",
    "formalize",
    "heavy",
    "lite",
    "narrow_agent_deny_paths",
    "paper_writing",
    "permission_with_deny_paths",
    "prove",
    "translate",
]
