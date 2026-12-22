#!/bin/bash
# Runs the checks. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B checks/check.py
python3 -B checks/check_comparison.py
python3 -B checks/mutation_test.py
python3 -B checks/two_loci.py
python3 -B checks/fixed_population.py
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null && [ -x "$HOME/.elan/bin/lean" ]; then
  export PATH="$PATH:$HOME/.elan/bin"
fi
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
else
  bash lean/check.sh
  echo "ALL CHECKS PASSED"
  exit 0
fi
echo "PYTHON CHECKS PASSED. The Lean files were NOT checked."
