#!/bin/bash
# Runs the checks. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B checks/check_grid.py
python3 -B checks/check_timing.py
python3 -B checks/audit_timing.py
python3 -B checks/family_blocks.py
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
else
  bash lean/check.sh
  echo "ALL CHECKS PASSED"
  exit 0
fi
echo "PYTHON CHECKS PASSED. The Lean file was NOT checked."
