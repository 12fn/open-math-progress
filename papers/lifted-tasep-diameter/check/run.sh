#!/bin/sh
# Tests for the paper: breadth-first search for small rings, the paths of the proof executed step by step, planted errors.
# Tests, not proofs. Compares the output and the figures with the stored files. Writes nothing in this folder.
# Less than a minute, one process. Needs Python 3.9 or later, standard library only. No network.
# PYTHON selects the Python program.
set -u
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
