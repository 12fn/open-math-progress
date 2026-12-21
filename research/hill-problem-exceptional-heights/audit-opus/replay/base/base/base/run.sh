#!/bin/bash
# Run from this directory under the resource-limited scope in README.md.
set -eu
export PYTHONDONTWRITEBYTECODE=1
python3 -B samples.py ascending
python3 -B samples.py descending
python3 -B enclose.py
python3 -B count.py
python3 -B crosscheck.py
python3 -B negative.py
bash lean_env.sh General.lean
bash lean_env.sh Counting.lean
echo "PASS all"
