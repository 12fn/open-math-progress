#!/bin/bash
# Runs every shipped check that works offline with Python alone. See README.md.
set -eu
cd "$(dirname "$0")"
python3 -B verify.py
python3 -B count.py
python3 -B audit-opus/witness_check.py
python3 -B mutation_test.py
new=$(mktemp -d)
trap 'rm -rf "$new"' EXIT
python3 -B generate.py "$new"
cmp "$new/witnesses-8-2.txt" witnesses-8-2.txt
cmp "$new/witnesses-9-3.txt" witnesses-9-3.txt
echo "Witness files rebuilt, identical."
echo "All chambers for n = 2 to 10 and r = 1 to 5 (about a minute):"
python3 -B all_chambers.py
echo "Solving the equations themselves for small sizes (about two minutes):"
python3 -B check_equations.py
echo "ALL CHECKS PASSED"
