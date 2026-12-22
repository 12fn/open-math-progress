#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
FC=${FC:-"$HOME/lean/formal-conjectures"}
compiler=$(command -v lean || true)
if [[ -z "$compiler" ]]; then
    echo "SKIP Lean (lean is unavailable)"
    exit 0
fi
# Avoid triggering an automatic toolchain download from an elan shim.
if command -v elan >/dev/null && [[ "$compiler" -ef "$(command -v elan)" ]]; then
    version=$(cat lean-toolchain)
    compiler="${ELAN_HOME:-$HOME/.elan}/toolchains/${version//\//--}"
    compiler="${compiler//:/---}/bin/lean"
    if [[ ! -x "$compiler" ]]; then
        echo "SKIP Lean ($version is not installed)"
        exit 0
    fi
fi
if [[ ! -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
    echo "SKIP Lean (set FC to a project with prebuilt Mathlib)"
    exit 0
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for dir in "$FC"/.lake/packages/*; do
    LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"
done
"$compiler" --version
for f in Base Lower Upper Deferred Data Mutations Main; do
    echo "Checking $f"
    "$compiler" -j2 -o "$out/$f.olean" "$f.lean"
done
