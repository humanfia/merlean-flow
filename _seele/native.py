"""Stock compiler checks in the workspace, independent of the Seele service."""

from __future__ import annotations

import hashlib
import re
from collections.abc import Callable

from hmz.flows import EnvFileNotFound, FilesEnvMixin, ShellEnvMixin

CONFIG = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")
ROOTS = ("Submission.lean", "Solution.lean")
Inputs = dict[str, str | None]


async def fingerprints(workspace: FilesEnvMixin, paths: set[str]) -> Inputs:
    """Include absences so adding an input also invalidates a previous check."""
    hashes: Inputs = {}
    for path in sorted(paths):
        try:
            hashes[path] = hashlib.sha256(await workspace.read(path)).hexdigest()
        except EnvFileNotFound:
            hashes[path] = None
    return hashes


async def snapshot(
    workspace: FilesEnvMixin,
    target: str,
    required: tuple[str, ...],
    imports: Callable[[str], list[str]],
) -> Inputs:
    """Cover unplanned local imports as well as the declared module closure."""
    inputs = await fingerprints(workspace, set(CONFIG))
    needed = {target, *(p.removeprefix("./") for p in required)}
    if target in ROOTS:
        needed.update(ROOTS)
    pending = list(needed)
    while pending:
        path = pending.pop()
        if not re.fullmatch(r"[\w'][\w'/-]*\.lean", path) or path in CONFIG:
            raise ValueError(f"invalid Stock Lean input {path!r}")
        if path in inputs:
            continue
        try:
            source = await workspace.read(path)
        except EnvFileNotFound:
            if path in needed or path.startswith("Submission/"):
                raise ValueError(f"missing Stock Lean input {path}") from None
            inputs[path] = None  # package import, currently no local override
            continue
        inputs[path] = hashlib.sha256(source).hexdigest()
        for name in imports(source.decode("utf-8-sig")):
            pending.append(name.replace(".", "/") + ".lean")
    return inputs


_STOCK_ENV = r"""
set -eu
bins=$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin
if [ -f lean-toolchain ]; then
    pin=$(sed 's|/|--|g;s|:|---|g' lean-toolchain)
    case $pin in
        *[!A-Za-z0-9._+-]*) exit 2 ;;
    esac
    toolbin=$HOME/.elan/toolchains/$pin/bin
    if [ ! -x "$toolbin/lean" ] && [ ! -x "$HOME/.elan/bin/lean" ]; then
        echo "stock toolchain unavailable: $pin" >&2
        exit 2
    fi
    bins=$toolbin:$bins
fi
exec env -i HOME="$HOME" PATH="$bins" LC_ALL=C.UTF-8 TMPDIR="${TMPDIR:-/tmp}" LEAN_NUM_THREADS=6 nice -n 10 "$@"
"""

# Copy the exact project inputs, never a rendered staging lakefile or the
# project's possibly foreign .lake/build. Keep a separate incremental Lake
# cache between checks. Serialize writers to it, including across processes.
# The only external artifacts are the project's pinned package dependencies.
_LAKE = r"""
set -eu
root=$PWD
cache=$root/.lake/merlean-stock
test ! -L "$root/.lake" && test ! -L "$cache" && test ! -L "$cache/build" || exit 2
mkdir -p "$cache/build"
test ! -L "$cache/lock" || exit 2
exec 9>>"$cache/lock"
flock 9
stage=$(mktemp -d "$cache/check.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
mkdir "$stage/.lake"
ln -s "$cache/build" "$stage/.lake/build"
if [ -d "$root/.lake/packages" ]; then
    ln -s "$root/.lake/packages" "$stage/.lake/packages"
fi
target=$1
expected=$2
shift 2
for file do
    mkdir -p "$stage/$(dirname "$file")"
    cp -- "$file" "$stage/$file"
done
cd "$stage"
printf '%s\n' "$expected" | sha256sum --check --strict --status
lake build "$target"
printf '%s\n' "$expected" | sha256sum --check --strict --status
for file do
    case "$file" in
        Solution.lean|Submission.lean|Submission/*.lean)
            test -s ".lake/build/lib/lean/${file%.lean}.olean" ;;
    esac
done
"""


async def compile_native(
    workspace: ShellEnvMixin, path: str, inputs: Inputs, timeout: float
) -> str | None:
    """Build in the stock toolchain without inherited Lean paths or service overlays."""
    project = any(inputs.get(f) for f in ("lakefile.toml", "lakefile.lean"))
    if not project:
        command = ["lean", "-j", "6", path]
    else:
        target = path
        if path in ROOTS:
            target = "Solution"
        elif path.startswith("Submission/"):
            target = "+" + path[:-5].replace("/", ".")
        files = sorted(p for p, digest in inputs.items() if digest)
        expected = "\n".join(f"{inputs[p]}  {p}" for p in files)
        command = ["sh", "-c", _LAKE, "merlean-stock-lake", target, expected, *files]
    result = await workspace.exec(
        [
            "sh",
            "-c",
            _STOCK_ENV,
            "merlean-native-stock",
            *command,
        ],
        timeout=timeout,
    )
    if result.returncode != 0:
        log = (result.stdout + "\n" + result.stderr).strip()
        return f"Stock Lean failed for {path} (rc={result.returncode})\n{log[-8000:]}"
    return None
