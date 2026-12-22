#!/usr/bin/env bash
# Runs all checks without network access. Says what it skips.
set -euo pipefail
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
skipped=""
"$PYTHON" -B checks/check.py
"$PYTHON" -B checks/mutate.py
if "$PYTHON" -c "import sympy" 2> /dev/null; then
  "$PYTHON" -B checks/independent.py
else
  echo "SKIPPED: checks/independent.py, because sympy is missing."
  skipped="$skipped checks/independent.py"
fi
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  skipped="$skipped lean/Split.lean"
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no Formal Conjectures checkout found. Set FC to its place."
  skipped="$skipped lean/Split.lean"
else
  if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/Split.lean; then
    echo "The Lean file uses a forbidden word." >&2
    exit 1
  fi
  output=$(bash lean/run.sh 2>&1) || { echo "$output"; exit 1; }
  echo "$output"
  expected=$(for name in interior bias model measured branch counterexample model_fixed_hot \
      counterexample_three interior_three patent_three a12_first a12_second; do
    echo "'Heat.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
  done)
  if [ "$output" != "$expected" ]; then
    echo "Unexpected Lean output" >&2
    exit 1
  fi
fi
if [ -n "$skipped" ]; then
  echo "CHECKS PASSED, BUT NOT RUN:$skipped"
else
  echo "ALL CHECKS PASSED"
fi
