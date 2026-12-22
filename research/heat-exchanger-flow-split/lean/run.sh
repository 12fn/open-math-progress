#!/usr/bin/env bash
# Compiles Split.lean against a prebuilt Mathlib. Fetches nothing.
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$FC/.lake/build/lib/lean"
export LEAN_NUM_THREADS=2
exec lean -j2 "${1:-Split.lean}"
