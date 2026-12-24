#!/bin/sh
# Tests for the paper: exact identities, the value, the splitting of the density, the flow, Hermite coefficients,
# distance correlations of several orders, planted errors. Tests, not proofs.
# Compares the output and the figures with the stored files. Writes nothing in this folder.
# A few seconds, one process. Needs Python 3.9 or later with numpy. No network.
# PYTHON selects the Python program.
set -u
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS OPENBLAS_NUM_THREADS
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
new=$(nice "$py" -I -B "$root/check/check.py") || { echo "$new"; fail "check.py found an error"; }
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "^ALL TESTS PASS$" || fail "a test failed"
echo "$new"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
