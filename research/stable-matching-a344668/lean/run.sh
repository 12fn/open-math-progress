#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_PATH="."
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean "$FC"/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
if (( $# == 0 )); then
  set -- Criterion.lean Counting.lean Marking.lean Packing.lean Arithmetic.lean
fi
for src in "$@"; do
  echo "Checking $src"
  lean -j1 -M 7800 -o "${src%.lean}.olean" "$src"
done
