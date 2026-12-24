#!/bin/sh
# proof.py: the computer part of the proof (exact arithmetic). check.py: tests with planted errors.
# Compares both outputs with the stored files in check/logs. Writes nothing. Less than a minute, one process.
# Needs Python 3.9 or later, standard library only. No network. PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")" > /dev/null && pwd) || fail "folder not found"
for f in proof check; do
  [ -f "$root/logs/$f.log" ] || fail "logs/$f.log is missing"
  new=$(cd "$root" && nice "$py" -B "$f.py") || { echo "$new"; fail "$f.py found an error"; }
  echo "$new"
  echo "$new" | diff "$root/logs/$f.log" - || fail "the output of $f.py differs from the stored file"
done
grep -q "^PROOF CONDITIONS HOLD$" "$root/logs/proof.log" || fail "proof.log"
grep -q "^ALL TESTS PASS$" "$root/logs/check.log" || fail "check.log"
echo "ALL CHECKS PASS"
