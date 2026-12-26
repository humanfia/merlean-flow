"""Exercise Lake coverage and import repair without a compiler or an endpoint."""

from __future__ import annotations

import asyncio
import hashlib
import json
from typing import Any

import pytest
from hmz.flows import ExecResult
from hmz.sdk.faking import FakeEnvDriver

from _core.plan_store import PlanStore
from _core.research_grade import GradeEngine
from _seele.runtime import SeeleBuildResult, SeeleClient, SeeleSearchResult
from _workflows import heavy
from _workflows.submission import (
    ROOT,
    SubmissionError,
    ds_type_sha,
    imports,
    inject_imports,
    module_name,
    preflight,
    verify_ds_types,
    wire_submission,
)


def _project(*paths: str) -> dict[str, Any]:
    files = [{"file": file, "status": "ok", "clean": True} for file in paths]
    modules = [
        {"name": file[:-5].replace("/", "."), "state": "built"} for file in paths
    ]
    files.append({"file": "Challenge.lean", "status": "failed", "clean": False})
    modules.append(
        {
            "name": "Challenge",
            "state": "failed",
            "messages": [
                {
                    "file": "Challenge.lean",
                    "severity": "error",
                    "text": "declaration uses sorry",
                }
            ],
        }
    )
    return dict(
        status="failed", error_kind="verdict", clean=False, modules=modules, files=files
    )


def test_no_false_positive_for_absent_or_unclean_child_or_missing_solution():
    payload = _project(ROOT, "Solution.lean", "Submission/Used.lean")
    scope = SeeleClient._scope_project_build
    parsed = SeeleBuildResult.model_validate(payload)
    assert scope(parsed, ROOT).is_clean_kernel_proof
    assert not scope(parsed, "Submission/Missing.lean").is_clean_kernel_proof
    assert not scope(parsed, ROOT, ("Submission/Missing.lean",)).is_clean_kernel_proof
    for field in ("files", "modules"):
        bad = parsed.model_copy(
            update={field: getattr(parsed, field)[:1] + getattr(parsed, field)[2:]}
        )
        assert not scope(bad, ROOT).is_clean_kernel_proof
        duplicated = parsed.model_copy(update={field: getattr(parsed, field) * 2})
        assert not scope(duplicated, ROOT).is_clean_kernel_proof
    for dirty in (None, False):
        parsed.files[2].clean = dirty
        assert not scope(parsed, ROOT).is_clean_kernel_proof
    parsed.files[2].clean = True
    parsed.modules[2].state = "failed"
    assert not scope(parsed, ROOT).is_clean_kernel_proof


def test_preserve_header_and_reject_bad_paths():
    text = "\ufeffmodule\r\nprelude\r\n/- nested /- test -/\nimport Submission.Alpha\n-/\r\npublic import Submission.Beta\r\n"
    updated = inject_imports(text, {"Submission/Alpha.lean", "Submission/Beta.lean"})
    assert updated.startswith("\ufeffmodule\r\nprelude\r\n")
    assert "import Submission.Alpha\r\npublic import Submission.Beta" in updated
    assert inject_imports(updated, {"Submission/Alpha.lean"}) == updated
    for path in [
        "Submission.lean",
        "Solution.lean",
        "Submission/.lake/A.lean",
        "Submission/../X.lean",
        "Submission/X\n.lean",
    ]:
        with pytest.raises(SubmissionError):
            module_name(path)


@pytest.mark.parametrize(
    "code",
    [
        "sorry",
        "admit",
        "axiom bad : False",
        "by native_decide",
        "import LeanPool.X",
        "import «LeanPool».Example",
        "import Solution",
        "import Submission",
        "unsafe def x := 0",
        "set_option debug.skipKernelTC true in\ntheorem t : True := trivial",
        "set_option maxHeartbeats 0 in\ntheorem t : True := trivial",
        "set_option synthInstance.maxHeartbeats 0 in\ntheorem t : True := trivial",
        "set_option maxHeartbeats 400000\ntheorem t : True := trivial",
    ],
)
def test_preflight(code):
    preflight(ROOT, f'/- /- {code} -/ -/\n-- {code}\ndef s := "{code}"')
    with pytest.raises(SubmissionError):
        preflight(ROOT, code)


def test_preflight_allows_scoped_set_option_in_root_and_helpers():
    scoped = "set_option maxHeartbeats 400000 in\ntheorem t : True := trivial\n"
    preflight(ROOT, scoped)
    preflight("Submission/Helper.lean", scoped)


def test_type_key_detects_text_drift_after_roundtrip():
    plan = PlanStore()
    node = plan.add_node("node", title="test", statement="∀ a : Nat, a = a")
    verify_ds_types(plan)
    assert node.type_sha == ds_type_sha(node.statement)
    copy = PlanStore.from_json(plan.to_json())
    assert copy.get_node("node").type_sha == node.type_sha
    copy.get_node("node").statement = "False"
    with pytest.raises(SubmissionError, match="type_sha"):
        verify_ds_types(copy)


async def test_declared_and_unplanned_dependencies_and_cycle():
    plan = PlanStore()
    plan.add_node("a", title="A", statement="True", lean_file="Submission/A.lean")
    node = plan.add_node(
        "b", title="B", statement="True", lean_file="Submission/B.lean", deps=["a"]
    )
    ws = FakeEnvDriver(
        files={
            ROOT: "import Mathlib\nexample : True := by sorry",
            "Submission/A.lean": "import Submission.Extra\n",
            "Submission/Extra.lean": "import Mathlib\n",
            "Submission/B.lean": "theorem b : True := trivial",
        },
        run=lambda *_: ExecResult(0, "", ""),
    )
    closure = await wire_submission(ws, plan, node)
    assert closure == [
        "Submission/Extra.lean",
        "Submission/A.lean",
        "Submission/B.lean",
    ]
    assert (await ws.read("Submission/B.lean")).startswith(b"import Submission.A\n")
    assert (await ws.read(ROOT)).startswith(b"import Submission.B\n")
    await ws.write("Submission/Extra.lean", b"import Submission.B\n")
    with pytest.raises(SubmissionError, match="cyclic"):
        await wire_submission(ws, plan, node)


async def test_parallel_children_and_root_repair_with_real_scoping(monkeypatch):
    plan = PlanStore()
    children = [f"Submission/C{i}.lean" for i in range(14)]
    root = b"import Mathlib\ntheorem target : True := by sorry\n"
    solution = b"import Submission\n"
    files = {ROOT: root, "Solution.lean": solution, "lakefile.toml": b'name = "test"'}
    for i, path in enumerate(children):
        plan.add_node(
            str(i), title=str(i), statement="True", lean_file=path, lean_decl=f"c{i}"
        )
        files[path] = f"theorem c{i} : True := trivial\n".encode()
    plan.add_node(
        "root",
        title="target",
        statement="True",
        lean_decl="target",
        lean_file=ROOT,
        deps=list(plan.nodes),
    )
    verify_ds_types(plan)
    frozen = [n.type_sha for n in plan.nodes.values()]
    checked = []

    async def run(cmd, *_):
        argv = getattr(cmd, "argv", cmd)
        if "seele-stock-check" in argv:
            from tests.kit import native_response

            return native_response(argv, ws)
        if "build" not in argv:
            return ExecResult(0, "[]", "")
        assert argv[-1] == "."
        text = (await ws.read(ROOT)).decode()
        attached = [p for p in children if module_name(p) in imports(text)]
        data = _project(*attached, ROOT, "Solution.lean")
        if "sorry" in text:
            for i in (-3, -2):
                data["files"][i].update(status="failed", clean=False)
                data["modules"][i]["state"] = "failed"
        checked.append(len(attached))
        await asyncio.sleep(0)
        return ExecResult(1, json.dumps(data), "")

    ws = FakeEnvDriver(files=files, run=run)
    client = SeeleClient(ws, endpoint="unix:///seele")

    class Prover:
        async def spawn(self):
            return None

    async def prove(agent, prompt, **kwargs):
        assert "FILE: Submission.lean" in prompt
        text = await ws.read(ROOT)
        assert len(imports(text.decode())) == 15
        # Simulate an editor replacing the complete header with the starter.
        await ws.write(ROOT, root.replace(b"sorry", b"trivial"))
        return heavy.CompileFixReport(file=ROOT, decl="target")

    monkeypatch.setattr(heavy, "run_structured", prove)
    engine = GradeEngine()
    engine.freeze_anchor(
        decl_name="target", lean_file=ROOT, signature="theorem target : True"
    )
    assert await heavy._drive_ready_dag(
        "root",
        prover=Prover(),
        explorer=None,
        workspace=ws,
        seele=client,
        plan_store=plan,
        grade_engine=engine,
        max_parallel_nodes=6,
        max_compile_attempts=1,
        require_disk_anchors=True,
    )
    assert len(checked) == 15 and checked[-1] == 14
    assert len(imports((await ws.read(ROOT)).decode())) == 15
    assert await ws.read("Solution.lean") == solution
    assert all(n.status == "PROVED" and n.proof_hash for n in plan.nodes.values())
    assert [n.type_sha for n in plan.nodes.values()] == frozen
    await ws.write(ROOT, root)
    rejected = await heavy._build_node(plan.get_node("root"), ws, client, plan, {})
    assert "forbidden sorry" in rejected.error
    assert len(checked) == 15


async def test_changed_inputs_void_receipt():
    store = PlanStore()
    n = store.add_node("t", title="t", statement="True", lean_file=ROOT, lean_decl="t")
    ws = FakeEnvDriver(
        files={
            ROOT: "theorem t : True := trivial",
            "Solution.lean": "import Submission",
        }
    )

    class MutatingClient:
        async def build(self, *args, **kwargs):
            await ws.write(ROOT, b"theorem t : True := by sorry")
            return SeeleBuildResult.model_validate(_project(ROOT, "Solution.lean"))

    result = await heavy._build_node(n, ws, MutatingClient(), store, {})
    assert result.status == "failed" and "changed during build" in result.error


def test_search_context_excludes_other_campaigns():
    result = SeeleSearchResult.model_validate(
        dict(
            query="q",
            hits=[
                dict(name="private", module="Mathlib.Foo", source="library"),
                dict(name="other", module="Submission.Solution"),
                dict(
                    name="valid",
                    module="Mathlib.Bar",
                    signature="a" * 800,
                    doc="omitted",
                ),
            ],
        )
    )
    assert heavy._search_context(result) == [
        dict(name="valid", module="Mathlib.Bar", signature="a" * 200)
    ]


async def test_missing_project_never_falls_back_to_single_file():
    client = SeeleClient(FakeEnvDriver(), endpoint="unix:///offline")
    result = await client.build(ROOT)
    assert result.has_infra_fault and not result.is_clean_kernel_proof


async def test_failed_node_gets_one_budget_per_dispatch(monkeypatch):
    store = PlanStore()
    for name in ["stuck", "b", "c", "t", "outside"]:
        deps = {"c": ["b"], "t": ["c", "stuck"]}.get(name, [])
        store.add_node(
            name, title=name, statement="True", lean_file=f"{name}.lean", deps=deps
        )
    ws = FakeEnvDriver(files={n.lean_file: b"" for n in store.nodes.values()})
    calls = []

    async def prove(node, **kw):
        calls.append(node.id)
        if node.id == "stuck":
            store.mark_failed(node.id, reason="spent")
            return False
        store.mark_proved(
            node.id,
            proof_hash="test",
            native_inputs={node.lean_file: hashlib.sha256(b"").hexdigest()},
        )
        return True

    monkeypatch.setattr(heavy, "_prove_node_with_fence", prove)
    assert not await heavy._drive_ready_dag(
        "t",
        prover=None,
        explorer=None,
        workspace=ws,
        seele=None,
        plan_store=store,
        grade_engine=GradeEngine(),
    )
    assert sorted(calls) == ["b", "c", "stuck"]
