#!/bin/sh
# Reruns the checks and the figure, one process at a time, and compares the results with the stored files. Writes nothing.
# About 10 seconds on one core. Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
# The certificate of the second proof has its own script, certificate/run.sh.
set -u
unset PYTHONOPTIMIZE    # it would switch off the assert statements
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
new=$(nice "$py" -I -B "$root/check/check.py") || { echo "$new"; fail "check.py stopped with an error"; }
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "ALL TESTS PASS" || fail "a test failed"
echo "check: output matches"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
