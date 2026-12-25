"""Transport and integrity checks at the Seele CLI boundary."""

from __future__ import annotations

import asyncio
import json
from typing import Any

import pytest
from hmz.flows import EnvCommandTimeout, ExecResult

from _core.research_grade import GradeEngine
from _seele.runtime import SeeleBuildResult, SeeleClient


class _Shell:
    def __init__(self, *responses: ExecResult | BaseException) -> None:
        self.responses = iter(responses)
        self.commands: list[list[str]] = []

    async def exec(self, argv: list[str], *, timeout: float) -> ExecResult:
        self.commands.append(argv)
        result = next(self.responses)
        if isinstance(result, BaseException):
            raise result
        return result


def _client(shell: _Shell, attempts: int = 1) -> SeeleClient:
    return SeeleClient(
        shell,
        endpoint="unix:///seele.sock",
        max_infra_retries=attempts,
        retry_delay_seconds=0,
    )


def _ok(**updates: Any) -> str:
    return json.dumps(
        {
            "status": "ok",
            "clean": True,
            "modules": [{"name": "M", "state": "built", "messages": []}],
            "files": [{"file": "M.lean", "status": "ok", "clean": True}],
            **updates,
        }
    )


@pytest.mark.parametrize(
    "stdout",
    [
        "",
        "[]",
        "{}",
        '{"status": "ok"}',
        "garbled",
        _ok() + "\n" + _ok(),
        '{"status":"failed",' + _ok()[1:],
        _ok(modules=[]),
        _ok(files=[]),
        _ok(clean=False),
        _ok(transport_lost=True),
        _ok(error="service unavailable"),
        _ok(error_kind="infra"),
        _ok(error_code="WORKER_INFRA_ERROR"),
        _ok(messages=[{"severity": "error", "text": "top-level failure"}]),
        _ok(modules=[{"name": "M", "state": "failed"}]),
        _ok(files=[{"file": "M.lean", "status": "ok", "clean": False}]),
        _ok(files=[{"file": "M.lean", "status": "failed"}]),
        _ok(files=[{"file": "M.lean", "status": "ok", "clean": "true"}]),
        _ok(files=[{"file": "Wrong.lean", "status": "ok"}]),
        _ok(
            scheme_c_results={
                "M": {"status": "native_pass", "verifier_fault": "worker"}
            }
        ),
    ],
)
async def test_invalid_or_incomplete_success_is_never_evidence(stdout: str) -> None:
    res = await _client(_Shell(ExecResult(0, stdout, ""))).build("M.lean")
    assert res.status == "failed"
    assert not res.is_clean_kernel_proof
    assert not GradeEngine().verify_seele_evidence(res).passed


@pytest.mark.parametrize(
    "failure",
    [
        EnvCommandTimeout(),
        ConnectionResetError(),
        ExecResult(125, "", "seele: cannot reach the Service"),
        ExecResult(137, _ok(), "killed"),
        ExecResult(
            1, _ok(status="failed", clean=False, error_code="WORKER_INFRA_ERROR"), ""
        ),
    ],
)
async def test_transient_failure_retries_fresh(failure: ExecResult | Exception) -> None:
    shell = _Shell(failure, ExecResult(0, _ok(), ""))
    res = await _client(shell, 2).build("M.lean")
    assert res.attempts == 2 and res.is_clean_kernel_proof
    assert "--force" not in shell.commands[0]
    assert "--force" in shell.commands[1]


async def test_permanent_infra_fault_and_compiler_verdict_stop_retry() -> None:
    for kind in ("infra", "verdict"):
        shell = _Shell(
            ExecResult(
                1,
                _ok(status="failed", clean=False, retryable=False, error_kind=kind),
                "",
            )
        )
        res = await _client(shell, 3).build("M.lean")
        assert not res.is_clean_kernel_proof
        assert res.attempts == 1
        assert res.has_infra_fault is (kind == "infra")


async def test_retry_budget_exhaustion_and_cancellation() -> None:
    shell = _Shell(EnvCommandTimeout(), EnvCommandTimeout())
    res = await _client(shell, 2).build("M.lean")
    assert res.attempts == 2 and res.has_infra_fault
    assert not res.is_clean_kernel_proof
    with pytest.raises(asyncio.CancelledError):
        await _client(_Shell(asyncio.CancelledError()), 2).build("M.lean")


async def test_single_file_blob_receipt_needs_matching_module() -> None:
    name = "Seele.S" + "f" * 64
    file = name.replace(".", "/") + ".lean"
    for module in (name, "Bad"):
        data = _ok(
            modules=[{"name": module, "state": "cached", "messages": []}],
            files=[{"file": file, "status": "ok", "clean": True}],
        )
        res = await _client(_Shell(ExecResult(0, data, ""))).build("M.lean")
        assert res.is_clean_kernel_proof is (module == name)


async def test_search_failure_never_surfaces_partial_hits() -> None:
    shell = _Shell(EnvCommandTimeout(), ExecResult(1, '[{"name":"partial"}]', ""))
    for _ in range(2):
        res = await _client(shell).search("theorem")
        assert res.error and not res.hits


def test_grade_rejects_invalid_result_models() -> None:
    for payload in (_ok(clean=False), _ok(messages=[{"text": "uses sorryAx"}])):
        result = SeeleBuildResult.model_validate_json(payload)
        assert not result.is_clean_kernel_proof
        assert not GradeEngine().verify_seele_evidence(result).passed


async def test_service_requires_lease(monkeypatch):
    import sys

    from _seele.runtime import open_seele

    monkeypatch.setitem(sys.modules, "hmzprover.seele_service.client", None)
    with pytest.raises(RuntimeError, match="authenticated"):
        async with open_seele(_Shell(), seele_endpoint="@service:isolated"):
            pytest.fail("missing authenticated bridge must fail closed")
