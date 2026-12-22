#!/bin/bash
# Runs the shipped checks. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B checks/mutate.py
new=$(mktemp -d)
trap 'rm -rf "$new"' EXIT
python3 -B checks/build.py "$new/full.json"
cmp "$new/full.json" checks/full.json
echo "PASS: certificates rebuilt, identical"
python3 -B checks/example.py
bash lean/check.sh
echo "ALL CHECKS PASSED"
