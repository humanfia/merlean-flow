"""Deterministic offline proof-plan DAG store with downstream invalidation and persistence."""

from __future__ import annotations

import datetime
import re
from collections import deque
from pathlib import Path
from typing import Any, Literal

from hmz.flows import EnvFileNotFound, FilesEnvMixin
from pydantic import BaseModel, Field

NodeStatus = Literal[
    "PENDING", "READY", "IN_PROGRESS", "PROVED", "FAILED", "INVALIDATED"
]
NodeClass = Literal["ROUTINE", "COMPUTATION", "NOVEL", "CITED", "DEFINITION", "TARGET"]
NoteKind = Literal["belief", "counterexample", "dead_end", "threshold", "literature"]


class PlanStoreError(Exception):
    """Base error for plan store operations."""


class CycleError(PlanStoreError):
    """Raised when adding or revising a node would introduce a dependency cycle."""


class NodeNotFoundError(PlanStoreError):
    """Raised when referencing a plan node ID that does not exist."""


def _utc_now() -> str:
    return datetime.datetime.now(datetime.UTC).isoformat()


class PlanNode(BaseModel):
    """A single formal statement or lemma node in the proof-plan DAG."""

    id: str
    title: str
    statement: str
    lean_file: str = ""
    lean_decl: str = ""
    node_class: NodeClass = "NOVEL"
    deps: list[str] = Field(default_factory=list)
    status: NodeStatus = "PENDING"
    route_id: str | None = None
    signature_hash: str | None = None
    type_sha: str | None = None
    proof_hash: str | None = None
    native_inputs: dict[str, str | None] = Field(default_factory=dict)
    version: int = 1
    metadata: dict[str, Any] = Field(default_factory=dict)


class InformalNote(BaseModel):
    """A banked informal research note (never importable as a formal dependency)."""

    id: str
    topic: str
    content: str
    kind: NoteKind = "belief"
    evidence: str = ""
    node_ids: list[str] = Field(default_factory=list)
    created_at: str = Field(default_factory=_utc_now)


class FailureRecord(BaseModel):
    """A recorded build or proof failure for a plan node."""

    node_id: str
    attempt: int
    reason: str
    diagnostics: list[str] = Field(default_factory=list)
    recorded_at: str = Field(default_factory=_utc_now)


class PlanGraph(BaseModel):
    """Serializable snapshot of the proof-plan DAG, notes, and failure log."""

    project_id: str = "merlean"
    schema_version: int = 2
    nodes: dict[str, PlanNode] = Field(default_factory=dict)
    notes: list[InformalNote] = Field(default_factory=list)
    failures: list[FailureRecord] = Field(default_factory=list)


class PlanStore:
    """Deterministic proof-plan DAG store with transitive downstream invalidation."""

    def __init__(
        self,
        project_id: str = "merlean",
        *,
        graph: PlanGraph | None = None,
    ) -> None:
        self._graph = graph if graph is not None else PlanGraph(project_id=project_id)

    @property
    def graph(self) -> PlanGraph:
        return self._graph

    @property
    def project_id(self) -> str:
        return self._graph.project_id

    @property
    def nodes(self) -> dict[str, PlanNode]:
        return self._graph.nodes

    @property
    def notes(self) -> list[InformalNote]:
        return self._graph.notes

    @property
    def failures(self) -> list[FailureRecord]:
        return self._graph.failures

    def get_node(self, node_id: str) -> PlanNode:
        node = self._graph.nodes.get(node_id)
        if node is None:
            raise NodeNotFoundError(f"unknown plan node: {node_id}")
        return node

    def add_node(
        self,
        node_id: str,
        *,
        title: str,
        statement: str,
        lean_file: str = "",
        lean_decl: str = "",
        node_class: NodeClass = "NOVEL",
        deps: list[str] | None = None,
        route_id: str | None = None,
        signature_hash: str | None = None,
        type_sha: str | None = None,
        metadata: dict[str, Any] | None = None,
    ) -> PlanNode:
        """Add a new node (or replace an existing unproved node) after DAG cycle checks."""
        clean_deps = list(dict.fromkeys(deps or []))
        if node_id in clean_deps:
            raise CycleError(f"node {node_id!r} cannot depend on itself")
        self._assert_acyclic(node_id, clean_deps)

        status: NodeStatus = "READY" if self._all_deps_proved(clean_deps) else "PENDING"
        node = PlanNode(
            id=node_id,
            title=title,
            statement=statement,
            lean_file=lean_file,
            lean_decl=lean_decl,
            node_class=node_class,
            deps=clean_deps,
            status=status,
            route_id=route_id,
            signature_hash=signature_hash,
            type_sha=type_sha,
            metadata=dict(metadata or {}),
        )
        self._graph.nodes[node_id] = node
        return node

    def revise_node(
        self,
        node_id: str,
        *,
        statement: str | None = None,
        deps: list[str] | None = None,
        lean_file: str | None = None,
        lean_decl: str | None = None,
        signature_hash: str | None = None,
    ) -> list[str]:
        """Revise a node and transitively invalidate all downstream dependent nodes.

        Returns the deterministically sorted list of invalidated downstream node IDs.
        """
        node = self.get_node(node_id)
        new_deps = list(dict.fromkeys(deps)) if deps is not None else list(node.deps)
        if node_id in new_deps:
            raise CycleError(f"node {node_id!r} cannot depend on itself")
        self._assert_acyclic(node_id, new_deps)

        node.deps = new_deps
        if statement is not None:
            node.statement = statement
        if lean_file is not None:
            node.lean_file = lean_file
        if lean_decl is not None:
            node.lean_decl = lean_decl
        if signature_hash is not None:
            node.signature_hash = signature_hash

        node.version += 1
        node.native_inputs.clear()
        node.proof_hash = None
        node.status = "READY" if self._all_deps_proved(node.deps) else "PENDING"

        downstream = self.downstream_dependents(node_id)
        invalidated: list[str] = []
        for dep_id in downstream:
            dep_node = self._graph.nodes[dep_id]
            if dep_node.status in ("PROVED", "IN_PROGRESS", "READY"):
                dep_node.status = "INVALIDATED"
                dep_node.proof_hash = None
                dep_node.native_inputs.clear()
                invalidated.append(dep_id)
        return sorted(invalidated)

    def invalidate_proofs(self, changed: set[str]) -> set[str]:
        """Revoke receipts for changed modules and every downstream consumer."""
        affected = set(changed)
        for nid in changed:
            affected.update(self.downstream_dependents(nid))
        for nid in affected:
            node = self.get_node(nid)
            if node.status == "PROVED":
                node.status = "INVALIDATED"
            node.proof_hash = None
            node.native_inputs.clear()
        return affected

    def mark_in_progress(self, node_id: str) -> PlanNode:
        node = self.get_node(node_id)
        node.status = "IN_PROGRESS"
        return node

    def mark_proved(
        self,
        node_id: str,
        *,
        proof_hash: str | None = None,
        native_inputs: dict[str, str | None] | None = None,
    ) -> PlanNode:
        node = self.get_node(node_id)
        node.status = "PROVED"
        node.proof_hash = proof_hash
        node.native_inputs = dict(native_inputs or {})
        self._refresh_readiness()
        return node

    def mark_failed(
        self,
        node_id: str,
        *,
        reason: str,
        diagnostics: list[str] | None = None,
    ) -> FailureRecord:
        node = self.get_node(node_id)
        self.invalidate_proofs({node_id})
        node.status = "FAILED"
        attempt = sum(1 for f in self._graph.failures if f.node_id == node_id) + 1
        record = FailureRecord(
            node_id=node_id,
            attempt=attempt,
            reason=reason,
            diagnostics=list(diagnostics or []),
        )
        self._graph.failures.append(record)
        return record

    def add_note(
        self,
        *,
        topic: str,
        content: str,
        kind: NoteKind = "belief",
        evidence: str = "",
        node_ids: list[str] | None = None,
    ) -> InformalNote:
        note = InformalNote(
            id=f"note-{len(self._graph.notes) + 1:04d}",
            topic=topic,
            content=content,
            kind=kind,
            evidence=evidence,
            node_ids=list(node_ids or []),
        )
        self._graph.notes.append(note)
        return note

    def ready_nodes(self, *, route_id: str | None = None) -> list[PlanNode]:
        """Return deterministically sorted nodes ready for compile-fix dispatch."""
        ready: list[PlanNode] = []
        for node_id in sorted(self._graph.nodes):
            node = self._graph.nodes[node_id]
            if route_id is not None and node.route_id not in (None, route_id):
                continue
            if node.status in (
                "PENDING",
                "READY",
                "INVALIDATED",
                "FAILED",
            ) and self._all_deps_proved(node.deps):
                ready.append(node)
        return ready

    def downstream_dependents(self, node_id: str) -> list[str]:
        """Return all transitive dependents of ``node_id`` in deterministic order."""
        reverse: dict[str, list[str]] = {}
        for nid, node in self._graph.nodes.items():
            for dep in node.deps:
                reverse.setdefault(dep, []).append(nid)

        visited: set[str] = set()
        queue: deque[str] = deque(sorted(reverse.get(node_id, [])))
        while queue:
            curr = queue.popleft()
            if curr in visited:
                continue
            visited.add(curr)
            for nxt in sorted(reverse.get(curr, [])):
                if nxt not in visited:
                    queue.append(nxt)
        return sorted(visited)

    def dependency_cone(self, target_id: str) -> list[str]:
        """Return ``target_id`` and all transitive dependencies in topological order."""
        self.get_node(target_id)
        order: list[str] = []
        visited: set[str] = set()
        visiting: set[str] = set()

        def dfs(nid: str) -> None:
            if nid in visited:
                return
            if nid in visiting:
                raise CycleError(f"cycle detected at node {nid!r}")
            visiting.add(nid)
            node = self._graph.nodes.get(nid)
            if node is not None:
                for dep in sorted(node.deps):
                    dfs(dep)
            visiting.remove(nid)
            visited.add(nid)
            order.append(nid)

        dfs(target_id)
        return order

    def is_cone_proved(self, target_id: str) -> bool:
        """True iff every node in ``target_id``'s dependency cone is PROVED."""
        cone = self.dependency_cone(target_id)
        return all(
            nid in self._graph.nodes and self._graph.nodes[nid].status == "PROVED"
            for nid in cone
        )

    def search(self, query: str, *, limit: int = 10) -> dict[str, list[dict[str, Any]]]:
        """Two-group search returning labeled ``formal`` nodes and ``informal`` notes."""
        tokens = [t for t in re.findall(r"[a-z0-9_]+", query.lower()) if len(t) > 1]
        if not tokens:
            return {"formal": [], "informal": []}

        def score_text(text: str) -> int:
            lower = text.lower()
            return sum(lower.count(tok) for tok in tokens)

        formal_scored: list[tuple[int, str, dict[str, Any]]] = []
        for nid, node in self._graph.nodes.items():
            haystack = f"{node.id} {node.title} {node.statement} {node.lean_decl}"
            sc = score_text(haystack)
            if sc > 0:
                formal_scored.append(
                    (
                        sc,
                        nid,
                        {
                            "id": node.id,
                            "title": node.title,
                            "statement": node.statement,
                            "lean_file": node.lean_file,
                            "lean_decl": node.lean_decl,
                            "status": node.status,
                            "score": sc,
                        },
                    )
                )
        formal_scored.sort(key=lambda item: (-item[0], item[1]))

        informal_scored: list[tuple[int, str, dict[str, Any]]] = []
        for note in self._graph.notes:
            haystack = f"{note.topic} {note.content} {note.evidence}"
            sc = score_text(haystack)
            if sc > 0:
                informal_scored.append(
                    (
                        sc,
                        note.id,
                        {
                            "id": note.id,
                            "topic": note.topic,
                            "kind": note.kind,
                            "content": note.content,
                            "evidence": note.evidence,
                            "score": sc,
                        },
                    )
                )
        informal_scored.sort(key=lambda item: (-item[0], item[1]))

        return {
            "formal": [item[2] for item in formal_scored[:limit]],
            "informal": [item[2] for item in informal_scored[:limit]],
        }

    def to_json(self) -> str:
        return self._graph.model_dump_json(indent=2)

    @classmethod
    def from_json(cls, raw: str) -> PlanStore:
        graph = PlanGraph.model_validate_json(raw)
        return cls(project_id=graph.project_id, graph=graph)

    def save_to_path(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.to_json(), encoding="utf-8")

    @classmethod
    def load_from_path(cls, path: Path, *, project_id: str = "merlean") -> PlanStore:
        if not path.is_file():
            return cls(project_id=project_id)
        return cls.from_json(path.read_text(encoding="utf-8"))

    async def save_to_env(self, env: FilesEnvMixin, path: str) -> None:
        await env.write(path, self.to_json().encode("utf-8"))

    @classmethod
    async def load_from_env(
        cls, env: FilesEnvMixin, path: str, *, project_id: str = "merlean"
    ) -> PlanStore:
        try:
            raw = await env.read(path)
        except EnvFileNotFound:
            return cls(project_id=project_id)
        return cls.from_json(raw.decode("utf-8"))

    def _all_deps_proved(self, deps: list[str]) -> bool:
        return all(
            dep in self._graph.nodes and self._graph.nodes[dep].status == "PROVED"
            for dep in deps
        )

    def _refresh_readiness(self) -> None:
        for node in self._graph.nodes.values():
            if node.status in ("PENDING", "INVALIDATED") and self._all_deps_proved(
                node.deps
            ):
                node.status = "READY"

    def _assert_acyclic(self, candidate_id: str, candidate_deps: list[str]) -> None:
        # Adding edge candidate_id -> dep creates a cycle iff candidate_id is reachable from dep.
        stack = list(candidate_deps)
        seen: set[str] = set()
        while stack:
            curr = stack.pop()
            if curr == candidate_id:
                raise CycleError(
                    f"adding dependencies {candidate_deps!r} to {candidate_id!r} creates a cycle"
                )
            if curr in seen:
                continue
            seen.add(curr)
            existing = self._graph.nodes.get(curr)
            if existing is not None:
                stack.extend(existing.deps)
