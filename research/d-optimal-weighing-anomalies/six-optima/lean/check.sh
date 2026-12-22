#!/usr/bin/env bash
# Checks the two Lean files. Needs Lean 4.33.1 and a built Mathlib, found through
# FC, a checkout of formal-conjectures. Says so and stops if either is missing.
set -euo pipefail
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path. The Lean files were NOT checked."
  exit 0
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found, set FC to its place. The Lean files were NOT checked."
  exit 0
fi
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' Reduction.lean Values.lean; then
  echo "A Lean file uses a forbidden word." >&2
  exit 1
fi
LEAN_PATH="$FC/.lake/build/lib/lean"
for dir in "$FC"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"
done
export LEAN_PATH
output=$(lean -j1 Reduction.lean 2>&1 && lean -j1 Values.lean 2>&1) || { echo "$output"; exit 1; }
echo "$output"
printf '%s\n' "$output" | "${PYTHON:-python3}" -c '
import re,sys
allowed = {"propext","Classical.choice","Quot.sound"}
names = set()
for line in sys.stdin:
    m = re.fullmatch(r"\x27([\w.]+)\x27 (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line.strip())
    if not m or m[2] and not set(m[2].split(", ")) <= allowed:
        sys.exit("Unexpected Lean output: "+line)
    names.add(m[1].split(".")[-1])
if names != set("bipartite shift eq3 eq8 values34 values36 values38 values40".split()):
    sys.exit("Unexpected theorem list")
'
echo "LEAN CHECKS PASSED"
