#!/usr/bin/env bash
# Compiles the 14 Lean files in a temporary folder, checks the axioms, replays the result with leanchecker,
# and confirms that two altered versions are rejected.
# Needs Lean 4.33.1 and a built Mathlib. Set FC to a checkout of formal-conjectures (or any Lake project with that Mathlib).
# Exit status: 0 passed, 77 not run (no Lean or no Mathlib), 1 failed.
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
names="Model ValuesA1 ValuesA2 ValuesA3 ValuesA4 ValuesA5 BestA ValuesB1 ValuesB2 ValuesB3 ValuesB4 ValuesB5 BestB Main"
for name in $names; do
  echo "== $name"
  lean -j1 -o "$name.olean" "$name.lean" 2>&1 | tee "$name.log"
done
for t in not_conjecture51_nine exists_isOptimal conjecture51_one; do
  grep -qxF "'DetectorPlacement.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Main.log ||
    { echo "Unexpected axioms for $t" >&2; exit 1; }
done
if command -v leanchecker > /dev/null; then
  # shellcheck disable=SC2086
  leanchecker $names
  echo "leanchecker accepts all 14 files"
else
  echo "leanchecker not found. It comes with the Lean toolchain." >&2; exit 1
fi

reject() {  # file, sed command, description
  sed "$2" "$1.lean" > Altered.lean
  if cmp -s "$1.lean" Altered.lean; then echo "The altered version is not altered: $3" >&2; exit 1; fi
  if lean -j1 Altered.lean > Altered.log 2>&1; then echo "ACCEPTED an altered version: $3" >&2; exit 1; fi
  grep -q 'error' Altered.log || { echo "No Lean error for: $3" >&2; exit 1; }
  echo "rejected: $3"
}
reject ValuesA1 's/gA = 4151433454659/gA = 4151433454660/' "one value of (3,2,1,1,1,1) changed by 1"
reject Main 's/hN gB \[2, 2, 2, 2, 1\]/hN gB [3, 2, 2, 1, 1]/' "(2,2,2,2,1) replaced by (3,2,2,1,1)"
echo "LEAN CHECKS PASSED"
