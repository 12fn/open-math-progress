#!/bin/sh
# Reruns the tests, verifies the certificates and compares the results with the stored files. Writes nothing.
# About half a minute on one core, below 1 GB of memory. Needs Python 3.9 or later, standard library only. No SAT solver, no network. PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
new=$(nice "$py" -B "$root/check/check.py") || { echo "$new"; fail "check.py stopped with an error"; }
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "^ALL TESTS PASS$" || fail "a test failed"
echo "check: output matches"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
