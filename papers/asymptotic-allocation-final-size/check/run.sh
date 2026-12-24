#!/bin/sh
# Runs all checks and compares the output and the tables with the stored files. Writes nothing in this folder. About a minute,
# one process at a time. Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
"$py" -c "" || fail "Python not found, set PYTHON"
nice "$py" -I -B "$root/allocation.py" > /dev/null || fail "allocation.py does not run"
new=$(nice "$py" -I -B "$root/check/check.py") || { echo "$new"; fail "check.py found an error"; }
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "^ALL TESTS PASS$" || fail "a test failed"
echo "$new"
echo "ALL CHECKS PASS"
