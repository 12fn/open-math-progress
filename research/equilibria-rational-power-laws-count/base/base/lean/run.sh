#!/usr/bin/env bash
# Run from the project root. Only use the existing FC toolchain and built libraries.
set -euo pipefail
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=lean
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$lib"
done
for unit in "$@"; do
  taskset -c 0-3 lean -j 3 -R lean -o "lean/$unit.olean" "lean/$unit.lean"
done
