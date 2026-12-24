#!/bin/sh
# Tests the theorems of the paper from the definitions and compares the output and the figures with the stored files.
# Writes nothing in this folder. About ten seconds, one process.
# Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
# Not run here: check/more_graphs.py (about a minute) and check/table/orbits.cpp (C++, about 90 seconds); see their logs.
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
