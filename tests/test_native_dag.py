"""Native acceptance and content-based invalidation through the real flow client."""

import hashlib
import json

import pytest
from hmz.flows import ExecResult
from hmz.sdk.faking import FakeAgentDriver, FakeEnvDriver, run_fake

from _core.plan_store import PlanStore
from _core.research_grade import GradeEngine, GradeRecord
from _seele.runtime import NativeVerificationError, SeeleClient
from _workflows import heavy
from _workflows.submission import ROOT
from tests.kit import loaded, native_response
from tests.test_submission import _project
from tests.test_workflows import _audit_verdict, _formalization_spec, _route_pitch


class Project:
    """Spec always passes in scope. Scheme C and the native compiler can fail separately."""

    def __init__(self):
        self.calls = []
        self.reject = None
        self.edit_during = None
        self.compat = "ok"
        self.plan = PlanStore()
        files = {
            "lakefile.toml": 'name="test"',
            "Solution.lean": "import Submission\n",
            ROOT: "import Submission.Mid\nimport Submission.Other\n",
            "Submission/Mid.lean": "import Submission.Leaf\n",
            "Submission/Leaf.lean": "import Submission.Unplanned\n",
            "Submission/Unplanned.lean": "import Init\n",
            "Submission/Other.lean": "import Init\n",
        }
        for name, deps in (
            ("Leaf", []),
            ("Mid", ["Leaf"]),
            ("Other", []),
            ("root", ["Mid", "Other"]),
        ):
            self.plan.add_node(
                name,
                title=name,
                statement="",
                deps=deps,
                lean_file=ROOT if name == "root" else f"Submission/{name}.lean",
            )
        self.ws = FakeEnvDriver(files=files, run=self.run)

    async def run(self, cmd, env):
        argv = list(getattr(cmd, "argv", cmd))
        if "seele-stock-check" in argv:
            if self.compat == "unsupported":
                return ExecResult(204, "", "offline")
            reply = native_response(argv, env)
            if self.compat == "stale":
                data = json.loads(reply.stdout)
                for row in data["scheme_c_results"].values():
                    row.update(pre_sha256="0" * 64, post_sha256="0" * 64)
                return ExecResult(0, json.dumps(data), "")
            return reply
        if "merlean-stock-lake" in argv:
            target = argv[argv.index("merlean-stock-lake") + 1]
            self.calls.append(target)
            assert "LEAN_NUM_THREADS=6" in argv[2] and "env -i" in argv[2]
            assert "lakefile.toml" in argv
            assert "--force" not in argv
            if target == self.edit_during:
                self.edit_during = None
                await self.change("Leaf")
            if target == self.reject:
                return ExecResult(1, "", "deterministic timeout")
            return ExecResult(0, "", "")
        if "build" in argv:
            paths = [f for f in env.files if f.endswith(".lean")]
            return ExecResult(1, json.dumps(_project(*paths)), "")
        return ExecResult(0, "", "")

    async def change(self, name):
        path = f"Submission/{name}.lean"
        await self.ws.write(path, await self.ws.read(path) + b"-- upstream edit\n")

    async def drive(self):
        client = SeeleClient(self.ws, endpoint="offline", stock_compat="off")
        return await heavy._drive_ready_dag(
            "root",
            prover=None,
            explorer=None,
            workspace=self.ws,
            seele=client,
            plan_store=self.plan,
            grade_engine=GradeEngine(),
        )


@pytest.mark.parametrize("edit", ["Leaf", "Unplanned"])
async def test_resume_revalidates_transitive_imports_only(edit):
    project = Project()
    assert await project.drive()
    before = project.plan.get_node("Mid").proof_hash
    project.plan = PlanStore.from_json(project.plan.to_json())
    project.calls.clear()
    await project.change(edit)
    assert await project.drive()
    assert project.calls == ["+Submission.Leaf", "+Submission.Mid", "Solution"]
    assert project.plan.get_node("Mid").proof_hash != before
    project.calls.clear()
    assert await project.drive()
    assert project.calls == ["Solution"]


async def test_failure_on_downstream_recheck_revokes_saved_root():
    project = Project()
    assert await project.drive()
    project.calls.clear()
    project.reject = "+Submission.Mid"
    await project.change("Leaf")
    assert not await project.drive()
    assert project.calls == ["+Submission.Leaf", "+Submission.Mid"]
    saved = await PlanStore.load_from_env(project.ws, heavy.PLAN_STORE_PATH)
    assert saved.get_node("Mid").status == "FAILED"
    assert not saved.get_node("root").proof_hash
    assert not saved.is_cone_proved("root")
    assert saved.get_node("Other").status == "PROVED"
    with pytest.raises(NativeVerificationError, match="deterministic timeout"):
        heavy._raise_native_failure(saved, set(saved.nodes))


async def test_legacy_status_and_failed_fresh_root_never_count_as_success():
    project = Project()
    for node in project.plan.nodes.values():
        project.plan.mark_proved(node.id, proof_hash="old-spec")
    project.reject = "Solution"
    assert not await project.drive()
    assert set(project.calls[:-1]) == {
        "+Submission.Leaf",
        "+Submission.Mid",
        "+Submission.Other",
    }
    assert project.calls[-1] == "Solution"
    saved = await PlanStore.load_from_env(project.ws, heavy.PLAN_STORE_PATH)
    assert saved.get_node("root").status == "FAILED"
    assert not saved.is_cone_proved("root")


@pytest.mark.parametrize("compat", ["unsupported", "stale"])
async def test_auto_fallback_or_stale_hash_cannot_replace_native_receipt(compat):
    project = Project()
    project.compat = compat
    assert not await project.drive()
    assert not project.calls
    assert not any(n.status == "PROVED" for n in project.plan.nodes.values())


async def test_mid_build_edit_requires_a_new_native_pass():
    project = Project()
    project.edit_during = "Solution"
    assert await project.drive()
    assert project.calls[-3:] == ["+Submission.Leaf", "+Submission.Mid", "Solution"]
    assert project.calls.count("Solution") == 2


async def test_flow_does_not_return_success_when_last_native_check_fails():
    # The target succeeds at initial closure and fails only at the extra
    # requested-target check just before final grading.
    from tests.kit import make_seele_handler

    handler = make_seele_handler()
    calls = []

    def run(cmd, env):
        argv = list(getattr(cmd, "argv", cmd))
        if "merlean-native-stock" in argv:
            calls.append(argv[-1])
            if calls.count("MerLean/Main.lean") == 2:
                return ExecResult(1, "", "native rejection")
        return handler(cmd, env)

    ws = FakeEnvDriver(
        files={
            "MerLean/Main.lean": "theorem main_thm (n : Nat) : n + 0 = n := rfl",
            "MerLean/Helper.lean": "lemma helper (n : Nat) : n + 0 = n := rfl",
        },
        run=run,
    )
    with pytest.raises(NativeVerificationError, match="native rejection"):
        await run_fake(
            loaded("heavy"),
            "Test target",
            agents={
                "planner": FakeAgentDriver(reply=_formalization_spec()),
                "prover": FakeAgentDriver(reply="no turns expected"),
                "explorer": FakeAgentDriver(reply=_route_pitch()),
                "auditor": FakeAgentDriver(reply=_audit_verdict()),
            },
            local=ws,
            params={"angles": "induction", "target_files": "MerLean/Main.lean"},
        )
    saved = await PlanStore.load_from_env(ws, heavy.PLAN_STORE_PATH)
    assert not saved.is_cone_proved("T_main")
    assert saved.get_node("T_main").status == "FAILED"
    grade = GradeRecord.model_validate_json(ws.text(heavy.GRADE_RECORD_PATH))
    assert grade.grade not in ("GOLD", "SILVER")
    assert (
        saved.get_node("L1").native_inputs["MerLean/Helper.lean"]
        == hashlib.sha256(await ws.read("MerLean/Helper.lean")).hexdigest()
    )


async def test_partial_resume_follows_plan_edges_and_rejects_drift_in_lake_inputs():
    project = Project()
    assert await project.drive()
    project.plan.invalidate_proofs({"root"})
    # Separate the plan edge from the import edge. Even if an importer did
    # not explicitly record this helper, the plan edge revokes the receipt.
    project.plan.get_node("Mid").native_inputs.pop("Submission/Leaf.lean")
    await project.change("Leaf")
    changed = await heavy._invalidate_stale(project.ws, project.plan)
    assert changed == {"Leaf", "Mid", "root"}
    assert project.plan.get_node("Other").status == "PROVED"
    assert await project.drive()
    project.calls.clear()
    await project.ws.write("lakefile.toml", b'name="test"\n# different configuration\n')
    assert await project.drive()
    assert set(project.calls[:-1]) == {
        "+Submission.Leaf",
        "+Submission.Mid",
        "+Submission.Other",
    }
    assert project.calls[-1] == "Solution"
