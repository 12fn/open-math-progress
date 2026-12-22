#!/usr/bin/env bash
# Compiles the five files in a temporary folder and prints the axioms.
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp Window.lean Laws.lean Volumes.lean Recurrence.lean Main.lean lean-toolchain "$work"
cd "$work"
export LEAN_PATH="$work:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$FC/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
for file in Window Laws Volumes Recurrence; do
  lean -j1 -M2300 -o "$file.olean" "$file.lean"
done
lean -j1 -M2300 Main.lean
