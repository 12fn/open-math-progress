#!/bin/bash
# Runs every shipped check. The Lean step needs Lean and Mathlib, see README.md.
# Optional argument: a Python with numpy, scipy and mpmath, to run the referee's programs too.
set -eu
cd "$(dirname "$0")"
echo "== exact arithmetic"
python3 -B check.py
python3 -B mutation_test.py
if [ $# -ge 1 ]; then
  for f in witnesses theorem_tests criterion extension_tests extension_more; do
    echo "== referee: $f.py"
    (cd audit-opus && "$1" -B "$f.py")
  done
fi
echo "== Lean"
bash lean/check.sh
echo "ALL CHECKS PASSED"
