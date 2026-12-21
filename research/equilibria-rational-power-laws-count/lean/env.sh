#!/usr/bin/env bash
set -euo pipefail
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.33.1
export LEAN_PATH="$1"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$lib"
done
