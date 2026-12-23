#!/usr/bin/env bash
# Compiles the Lean file inside a project with a built Mathlib. See README.md for FC.
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$FC/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
lean -j1 LayerAlgebra.lean
