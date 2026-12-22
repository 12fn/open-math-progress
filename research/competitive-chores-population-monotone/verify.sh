#!/bin/bash
# Runs every shipped check. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B check_entry.py
python3 -B check_counts.py
python3 -B mutation_test.py
python3 -B audit-opus/one_entry.py
bash lean/check.sh
echo "ALL CHECKS PASSED"
