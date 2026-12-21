#!/usr/bin/env bash
set -euo pipefail
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=.
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
lean --version
if (($# == 0)); then set -- Algebra.lean Tables.lean; fi
for f in "$@"; do
  lean -j 2 "$f"
done
