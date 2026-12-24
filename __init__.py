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
from typing import Any, Literal

from hmz.flows import (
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
    ScratchDirEnvMixin,
    ShellEnvMixin,
    flow,
)
from pydantic import Field, field_validator

from _seele.runtime import open_seele
from _workflows.heavy import (
    DEFAULT_HEAVY_ANGLES,
    run_auto_research,
    run_formalize,
    run_prove,
    run_translate,
)
from _workflows.lite import DEFAULT_LITE_ANGLES, run_lite
from _workflows.paper_writing import PaperMode, run_paper_writing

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
# Role Agents (strict permission & skill boundaries)
# ---------------------------------------------------------------------------


class Planner(Agent):
    """Plans proof DAGs and drafts natural-language proofs; never records GOLD."""

    _permission = Permission(preset="workspace-write")
    _skills = ("nl-prover", "route-scout")


class Prover(Agent):
    """Runs compile-fix on assigned Lean 4 files backed by Seele build/search."""

    _permission = Permission(preset="workspace-write")
    _skills = ("compile-fix",)


class Explorer(Agent):
    """Read-only research scout for literature, Mathlib search, and route pitching."""

    _permission = Permission(preset="read-only")
    _skills = ("explore", "route-scout")


class Auditor(Agent):
    """Cold-start read-only referee for Faithfulness, Math, Decomposition, and Skeptic checks."""

    _permission = Permission(preset="read-only")
    _skills = ("skeptic",)


class Writer(Agent):
    """Isolated manuscript author; narrowed to read-only in audit mode."""

    _permission = Permission(preset="workspace-write")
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
    """Shared zero-config Seele connection & cluster sizing parameters."""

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
        default=2,
        ge=1,
        le=16,
        description="Concurrency bound for parallel route scouting.",
    )
    max_parallel_nodes: int = Field(
        default=3,
        ge=1,
        le=32,
        description="Concurrency bound for parallel READY-node compile-fix workers.",
    )
    max_compile_attempts: int = Field(
        default=3,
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
        default=3,
        ge=1,
        le=32,
        description="Concurrency bound for parallel READY-node compile-fix workers.",
    )
    max_compile_attempts: int = Field(
        default=3,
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
    max_compile_attempts: int = Field(
        default=3,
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
    prover = agents.get("prover")
    if params.enable_seele_certificate and prover is not None:
        async with open_seele(
            envs["workspace"],
            seele_env=envs.get("seele"),
            seele_pool=pools.get("seele_pool"),
            seele_endpoint=params.seele_endpoint,
            seele_account=params.seele_account,
            seele_workers=params.seele_workers,
            max_infra_retries=params.max_infra_retries,
        ) as seele:
            return await run_lite(
                task,
                planner=agents["planner"],
                explorer=agents["explorer"],
                auditor=agents["auditor"],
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
        planner=agents["planner"],
        explorer=agents["explorer"],
        auditor=agents["auditor"],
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
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
    ) as seele:
        return await run_auto_research(
            task,
            planner=agents["planner"],
            prover=agents["prover"],
            explorer=agents["explorer"],
            auditor=agents["auditor"],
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
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
    ) as seele:
        return await run_formalize(
            task,
            planner=agents["planner"],
            prover=agents["prover"],
            explorer=agents["explorer"],
            auditor=agents["auditor"],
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
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
    ) as seele:
        return await run_prove(
            task,
            prover=agents["prover"],
            explorer=agents["explorer"],
            auditor=agents["auditor"],
            workspace=envs["workspace"],
            seele=seele,
            ctx=ctx,
            target_files=params.target_files,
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
    async with open_seele(
        envs["workspace"],
        seele_env=envs.get("seele"),
        seele_pool=pools.get("seele_pool"),
        seele_endpoint=params.seele_endpoint,
        seele_account=params.seele_account,
        seele_workers=params.seele_workers,
        max_infra_retries=params.max_infra_retries,
    ) as seele:
        return await run_translate(
            task,
            planner=agents["planner"],
            auditor=agents["auditor"],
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
    return await run_paper_writing(
        task,
        writer=agents["writer"],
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
    "paper_writing",
    "prove",
    "translate",
]
