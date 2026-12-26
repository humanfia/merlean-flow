"""Shared test helpers for merlean-flow."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from hmz.flows import ExecResult
from hmz.runtime.flowing.engine import load_flow

ROOT = Path(__file__).resolve().parent.parent


def loaded(name: str = "heavy") -> Any:
    """Load `<root>:<name>` the same way `hmz exec -f` loads a flow entry."""
    return load_flow(f"{ROOT}:{name}", caller_globals={})


def native_response(argv, env):
    """Generate a source-bound Scheme C reply independent of the spec queue."""
    targets = next(
        (
            arg.split("=", 1)[1].split(",")
            for arg in argv
            if arg.startswith("SEELE_STOCK_MODULES=")
        ),
        [argv[-2].removesuffix(".lean").replace("/", ".")],
    )
    rows = {}
    for name in targets:
        path = name.replace(".", "/") + ".lean"
        sha = hashlib.sha256(env.files[path]).hexdigest()
        rows[name] = dict(
            file=path,
            status="native_pass",
            stock_verified=True,
            source_modified=False,
            pre_sha256=sha,
            post_sha256=sha,
            nanoda_verified=True,
        )
    return ExecResult(
        0,
        json.dumps(
            dict(
                status="ok",
                modules=[dict(name=n, state="built") for n in rows],
                files=[
                    dict(file=r["file"], status="ok", clean=True) for r in rows.values()
                ],
                scheme_c_results=rows,
            )
        ),
        "",
    )


def make_seele_handler(
    *,
    build_responses: list[dict[str, Any]] | None = None,
    stock_responses: list[dict[str, Any]] | tuple[()] | None = (),
    search_hits: list[dict[str, Any]] | None = None,
    manager_endpoint: str = "unix:///seele-test/seele.sock",
    recorded_commands: list[list[str]] | None = None,
):
    """Return a deterministic FakeEnvDriver `run` handler simulating the `seele` CLI."""
    queue = list(build_responses or [])
    stock_queue = list(stock_responses or [])
    hits = list(
        search_hits
        if search_hits is not None
        else [
            {
                "name": "Nat.add_comm",
                "module": "Init.Data.Nat.Basic",
                "source": "mathlib",
                "signature": "∀ (n m : Nat), n + m = m + n",
                "score": 0.99,
            }
        ]
    )

    def _handler(cmd: Any, _env: Any = None) -> ExecResult:
        argv = list(cmd.argv) if hasattr(cmd, "argv") else list(cmd)
        if recorded_commands is not None:
            recorded_commands.append(argv)

        # Strip optional leading `env K=V ...`
        idx = 0
        if argv and argv[0] == "env":
            idx = 1
            while idx < len(argv) and "=" in argv[idx]:
                idx += 1
        sub = argv[idx:]

        if "seele-stock-check" in sub:
            if stock_responses == ():
                return native_response(argv, _env)
            if stock_responses is None:
                return ExecResult(
                    204, "", "offline stub: seele python client unavailable\n"
                )
            payload = stock_queue.pop(0) if len(stock_queue) > 1 else stock_queue[0]
            rc = 0 if payload.get("status") == "ok" else 1
            return ExecResult(rc, json.dumps(payload), "")

        if len(sub) >= 3 and sub[0] == "seele" and sub[1] == "manager":
            if sub[2] == "start":
                return ExecResult(0, f"listening on {manager_endpoint}\n", "")
            return ExecResult(0, "stopped\n", "")

        if len(sub) >= 3 and sub[0] == "seele" and sub[1] == "worker":
            return ExecResult(0, "ok\n", "")

        if len(sub) >= 2 and sub[0] == "seele" and sub[1] == "build":
            if build_responses is None:
                path = sub[-1]
                name = path.removesuffix(".lean").replace("/", ".")
                payload = {
                    "status": "ok",
                    "modules": [{"name": name, "state": "built", "messages": []}],
                    "files": [{"file": path, "status": "ok", "clean": True}],
                }
            else:
                payload = queue.pop(0) if len(queue) > 1 else queue[0]
            rc = 0 if payload.get("status") == "ok" else 1
            return ExecResult(rc, json.dumps(payload), "")

        if len(sub) >= 2 and sub[0] == "seele" and sub[1] == "search":
            return ExecResult(0, json.dumps({"results": hits}), "")

        return ExecResult(0, "", "")

    return _handler
