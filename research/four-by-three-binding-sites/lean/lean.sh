#!/bin/bash
# Runs Lean on the given file. FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_NUM_THREADS=1
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
exec lean -j1 "$@"
