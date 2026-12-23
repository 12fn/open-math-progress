#!/usr/bin/env bash
# Compiles the six Lean files in a temporary folder and checks the axioms they use.
# Needs Lean 4.33.1 and a built Mathlib. Exit status 77 means "not run". Set FC to a checkout of formal-conjectures (or any Lake project with that Mathlib).
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
command -v lean > /dev/null || { echo "LEAN NOT RUN: lean is not on the path."; exit 77; }
ls -d "$FC"/.lake/packages/mathlib > /dev/null 2>&1 || { echo "LEAN NOT RUN: no built Mathlib found. Set FC to its project."; exit 77; }
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' ./*.lean; then
  echo "A Lean file uses a forbidden word." >&2; exit 1
fi
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
cp ./*.lean lean-toolchain "$tmp"; cd "$tmp"
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$tmp" LEAN_NUM_THREADS=1
lean --version
for name in Comb Weight Geom Main Struct Unique; do
  echo "== $name"
  lean -j1 -o "$name.olean" "$name.lean" 2>&1 | tee "$name.log"
done
for t in extracopularity_le icosahedron_attains icosahedron_maximises eq_of_max; do
  grep -qxF "'Ico.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Main.log Unique.log ||
    { echo "Unexpected axioms for $t" >&2; exit 1; }
done
echo "LEAN CHECKS PASSED"
