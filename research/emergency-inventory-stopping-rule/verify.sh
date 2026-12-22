#!/bin/bash
# Runs the checks. The last step needs Lean: put $HOME/.elan/bin on PATH, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B checks/check.py
python3 -B checks/mutate.py
python3 -B checks/check_zero_lead.py
python3 -B checks/check_lead_time.py
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path. Put \$HOME/.elan/bin on PATH."
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
else
  bash lean/check.sh
  echo "ALL CHECKS PASSED"
  exit 0
fi
echo "PYTHON CHECKS PASSED. The Lean files were NOT checked."
