#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
if [[ ! -r "$FC/lean-toolchain" || ! -r "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean" ]]; then
    echo "SKIP: Lean needs FC with a toolchain file and built Mathlib"
    exit 0
fi
# Use the installed binary directly so elan cannot download a toolchain.
version=$(cat "$FC/lean-toolchain")
installed="${ELAN_HOME:-$HOME/.elan}/toolchains/${version//\//--}"
binary="${installed//:/---}/bin/lean"
if [[ ! -x "$binary" ]]; then
    echo "SKIP: Lean toolchain $version is not installed under elan"
    exit 0
fi
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
export LEAN_NUM_THREADS=2
"$binary" --version
"$binary" -j2 -M2000 Enzyme.lean
