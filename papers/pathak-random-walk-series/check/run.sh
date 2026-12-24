#!/bin/sh
# Tests for the paper: the finite inequalities in exact arithmetic, planted errors, and the simulated figure (fixed seed).
# Tests, not proofs. Compares the output and the figures with the stored files. Writes nothing in this folder.
# Less than a minute, one process. Needs Python 3.9 or later, standard library only. No network.
# PYTHON selects the Python program.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
for part in check figure; do
  log="$root/check/logs/$part.log"
  [ -f "$log" ] || fail "check/logs/$part.log is missing"
  if [ $part = check ]; then new=$(nice "$py" -I -B "$root/check/check.py"); else new=$(nice "$py" -I -B "$root/figure/figure.py" check); fi || { echo "$new"; fail "$part.py found an error"; }
  echo "$new" | diff "$log" - || fail "the output differs from check/logs/$part.log"
  echo "$new"
done
echo "ALL CHECKS PASS"
