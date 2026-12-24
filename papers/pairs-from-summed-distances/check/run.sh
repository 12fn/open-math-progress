#!/bin/sh
# Runs the two certificates of the paper and compares their output, and the figure, with the stored files.
# Writes nothing in this folder. Less than a minute, one process at a time.
# Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
one=$(nice "$py" -I -B "$root/check/ranks.py") || { echo "$one"; fail "ranks.py found an error"; }
echo "$one"
two=$(nice "$py" -I -B "$root/check/second_solutions.py") || { echo "$two"; fail "second_solutions.py found an error"; }
echo "$two"
printf '%s\n%s\n' "$one" "$two" | diff "$log" - || fail "the output differs from check/logs/check.log"
[ "$(grep -c "ALL TESTS PASS$" "$log")" = 2 ] || fail "a test failed"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
