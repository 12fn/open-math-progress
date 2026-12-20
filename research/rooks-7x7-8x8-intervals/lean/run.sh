#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${FC:=$HOME/lean/formal-conjectures}"
test "$(cat "$FC/lean-toolchain")" = "$(cat lean-toolchain)"
export LEAN_PATH=.
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dir"
done
exec taskset -c 0-3 lean -j4 "${@:-Rooks.lean}"
