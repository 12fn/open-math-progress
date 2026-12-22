#!/bin/bash
# Runs the checks. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
FULL=yes
python3 -B checks/mutate.py
if python3 -c 'import numpy, scipy' 2> /dev/null; then
  python3 -B checks/small_seeds.py
else
  echo "NUMERICAL TEST SKIPPED: numpy or scipy is missing."
  FULL=no
fi
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  FULL=no
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
  FULL=no
else
  bash lean/check.sh
fi
if [ "$FULL" = yes ]; then
  echo "ALL CHECKS PASSED"
else
  echo "The checks that ran have passed. Some were SKIPPED, see above."
fi
