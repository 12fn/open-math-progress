#!/bin/bash
# Runs every shipped check. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B check_graphs.py
python3 -B check_stars.py
python3 -B mutation_test.py
new=$(mktemp -d)
trap 'rm -rf "$new"' EXIT
python3 -B make_certificates.py "$new"
cmp "$new/stars.json" certificates/stars.json
cmp "$new/graphs.json" certificates/graphs.json
echo "Certificates rebuilt, identical."
bash lean/check.sh
echo "ALL CHECKS PASSED"
