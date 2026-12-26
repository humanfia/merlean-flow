"""Manifest, entrypoint contract, and parameter validation tests."""

from __future__ import annotations

import pydantic
import pytest
from hmz.flows import Permission

from tests.kit import ROOT, loaded

EXPECTED_ENTRIES = (
    "lite",
    "heavy",
    "prove",
    "formalize",
    "translate",
    "paper_writing",
)

EXPECTED_SKILLS = (
    "compile-fix",
    "explore",
    "nl-prover",
    "route-scout",
    "skeptic",
    "paper-writing",
)


@pytest.mark.parametrize("entry_name", EXPECTED_ENTRIES)
def test_every_hmz_toml_entry_loads_and_is_resumable(entry_name: str) -> None:
    flow = loaded(entry_name)
    declared = flow.describe()
    assert declared.name == entry_name
    assert declared.resumable is True
    assert not declared.hidden


def test_bundled_skills_exist() -> None:
    for skill in EXPECTED_SKILLS:
        assert (ROOT / "skills" / skill / "SKILL.md").is_file()


def test_lite_contract_and_permissions() -> None:
    declared = loaded("lite").describe()
    roles = {r.name: r for r in declared.agents}
    assert list(roles) == ["planner", "explorer", "auditor", "prover"]
    assert roles["planner"].required is True
    assert roles["explorer"].required is True
    assert roles["explorer"].permission == Permission(preset="read-only")
    assert roles["auditor"].required is True
    assert roles["auditor"].permission == Permission(preset="read-only")
    assert roles["prover"].required is False
    assert roles["prover"].permission == Permission(preset="workspace-write")

    envs = {e.name: e for e in declared.envs}
    assert envs["workspace"].required is True
    assert envs["seele"].required is False
    pools = {p.name: p for p in declared.pools}
    assert pools["seele_pool"].required is False


def test_heavy_contract_and_params() -> None:
    declared = loaded("heavy").describe()
    roles = {r.name: r for r in declared.agents}
    assert list(roles) == ["planner", "prover", "explorer", "auditor"]
    assert roles["explorer"].permission == Permission(preset="read-only")
    assert roles["auditor"].permission == Permission(preset="read-only")

    params_cls = declared.params
    parsed = params_cls(
        angles="invariant, algebraic-identity",
        seele_workers=4,
        stock_compat="scheme_c_v3",
    )
    assert parsed.angles == ("invariant", "algebraic-identity")
    assert parsed.seele_workers == 4
    assert parsed.stock_compat == "scheme_c_v3"


def test_prove_params_validation() -> None:
    params_cls = loaded("prove").describe().params
    assert params_cls(target_files="A.lean, B.lean").target_files == (
        "A.lean",
        "B.lean",
    )
    with pytest.raises(pydantic.ValidationError, match="target_files"):
        params_cls(target_files="   ")


def test_paper_writing_contract() -> None:
    declared = loaded("paper_writing").describe()
    assert [r.name for r in declared.agents] == ["writer"]
    assert [e.name for e in declared.envs] == ["workspace"]
    params_cls = declared.params
    assert params_cls().mode == "compose"
    assert params_cls(mode="audit", version=3, file_ext="md").version == 3


def test_online_websearch_preserved_and_deny_paths_narrowing() -> None:
    from hmz.flows import Access

    from __init__ import Auditor, Explorer, Planner, Prover, Writer

    for role_cls in (Planner, Prover, Explorer, Auditor, Writer):
        assert role_cls._permission.network is True

    narrowed_planner = Planner.with_deny_paths(
        "/opt/sibling_benchmarks", "./Challenge.lean"
    )
    perm = narrowed_planner._permission
    assert perm.network is True
    assert perm.access("/opt/sibling_benchmarks") == Access.NONE
    assert perm.access("/opt/sibling_benchmarks/example/Solution.lean") == Access.NONE
    assert perm.access(".") == Access.WRITE
    assert perm.access("./Submission.lean") == Access.WRITE
    assert perm.access("./Challenge.lean") == Access.NONE
    assert Permission(preset="workspace-write", network=True).covers(perm)

    ro_perm = Explorer.permission_for(deny_paths=("/opt/sibling_benchmarks",))
    assert ro_perm.network is True
    assert ro_perm.access("/opt/sibling_benchmarks") == Access.NONE
    assert ro_perm.access(".") == Access.READ
    assert Permission(preset="read-only", network=True).covers(ro_perm)

    heavy_defaults = loaded("heavy").describe().params()
    assert heavy_defaults.max_parallel_nodes == 8
    assert heavy_defaults.max_compile_attempts == 6
    assert heavy_defaults.max_parallel_routes == 3
    assert heavy_defaults.stock_compat == "auto"
    prove_defaults = loaded("prove").describe().params(target_files="Submission.lean")
    assert prove_defaults.max_parallel_nodes == 8
    assert prove_defaults.max_compile_attempts == 6
    assert prove_defaults.stock_compat == "auto"
