"""Native proof receipts on synthetic, in-memory module closures."""

import pytest
from hmz.flows import ExecResult

from _core.plan_store import PlanStore
from _core.research_grade import GradeEngine
from _seele.runtime import NativeVerificationError, SeeleClient
from _workflows import heavy
from _workflows.submission import ROOT
from tests.test_native_dag import Project


async def test_clean_diagnostic_cannot_renew_a_native_receipt():
    project = Project()
    assert await project.drive()
    leaf = project.plan.get_node("Leaf")
    client = SeeleClient(project.ws, endpoint="offline", stock_compat="off")
    diagnostic = await client.build(leaf.lean_file, stock=False)
    assert diagnostic.is_clean_kernel_proof
    assert not diagnostic.native_inputs
    assert not await heavy._accept_native(
        leaf, diagnostic, project.ws, project.plan, GradeEngine(), "diagnostic"
    )

    saved = await PlanStore.load_from_env(project.ws, heavy.PLAN_STORE_PATH)
    with pytest.raises(NativeVerificationError, match="missing native"):
        heavy._raise_native_failure(saved, {"Leaf"})
    for name in ("Leaf", "Mid", "root"):
        node = saved.get_node(name)
        assert node.proof_hash is None
        assert not node.native_inputs
    assert saved.get_node("Other").status == "PROVED"


async def test_parallel_native_failures_preserve_both_diagnostics_and_inputs():
    class RejectLeaves(Project):
        async def run(self, cmd, env):
            result = await super().run(cmd, env)
            argv = getattr(cmd, "argv", cmd)
            if "merlean-stock-lake" in argv:
                target = argv[argv.index("merlean-stock-lake") + 1]
                return ExecResult(1, "", f"rejected {target}")
            return result

    project = RejectLeaves()
    # Pre-wire every import so that rechecking requires no source changes.
    await project.ws.write(
        ROOT, b"import Submission.Leaf\n" + await project.ws.read(ROOT)
    )
    original = dict(project.ws.files)
    for node in project.plan.nodes.values():
        project.plan.mark_proved(node.id, proof_hash="legacy")
    project.plan = PlanStore.from_json(project.plan.to_json())
    assert not await project.drive()
    assert sorted(project.calls) == ["+Submission.Leaf", "+Submission.Other"]

    saved = await PlanStore.load_from_env(project.ws, heavy.PLAN_STORE_PATH)
    assert {failure.node_id for failure in saved.failures} == {"Leaf", "Other"}
    for name in ("Leaf", "Other"):
        with pytest.raises(
            NativeVerificationError, match=rf"rejected \+Submission\.{name}"
        ):
            heavy._raise_native_failure(saved, {name})
    assert all(node.proof_hash is None for node in saved.nodes.values())
    for path, data in original.items():
        assert await project.ws.read(path) == data
