#!/bin/sh
# Replays the two lists of jumps, checks them and the steps of the proofs with separate code, and compares the output, the
# tables and the figure with the stored files. Writes nothing in this folder. A few seconds, one process at a time.
# Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
"$py" -c "" || fail "Python not found, set PYTHON"
nice "$py" -I -B "$root/replay.py" || fail "replay.py: a list does not lead to the enlarged solid"
new=$(nice "$py" -I -B "$root/check/check.py") || { echo "$new"; fail "check.py found an error"; }
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "^ALL TESTS PASS$" || fail "a test failed"
echo "$new"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
