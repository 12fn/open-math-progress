#!/bin/bash
# Usage: lean/run.sh FILE. FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
exec lean -j2 "$@"
