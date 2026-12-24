#!/bin/sh
# Builds the tours for all even sides up to 60, checks them and the steps of the proof with separate code, and compares
# the output and the figures with the stored files. Writes nothing in this folder. Less than a minute, one process at a time.
# Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
tours=
fail() { echo "CHECKS FAILED: $1"; [ -z "$tours" ] || rm -f "$tours"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
tours=$(mktemp) || fail "no temporary file"
nice "$py" -I -B "$root/check/all_tours.py" 60 > "$tours" || fail "all_tours.py stopped with an error"
new=$(nice "$py" -I -B "$root/check/check.py" 60 < "$tours") || { echo "$new"; fail "check.py found an error"; }
rm -f "$tours"; tours=
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "^ALL TESTS PASS$" || fail "a test failed"
echo "$new"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
