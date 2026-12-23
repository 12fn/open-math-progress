#!/bin/sh
# Rerun the checks and draw the picture again in a temporary folder, one process and one thread at a time.
# "sh check.sh" takes about one second and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'rm -f "$tmp/check.py" "$tmp/check.out" "$tmp/new.out" "$tmp/figure.py" "$tmp/figure.svg"; rmdir "$tmp"' EXIT
cp "$here/check.py" "$here/check.out" "$here/figure.py" "$tmp" || fail "check.py, check.out or figure.py is missing"
cd "$tmp" || fail "no temporary folder"
nice "$py" -I -B check.py > new.out || { cat new.out; fail "check.py stopped with an error"; }
diff check.out new.out || fail "the output differs from check.out"
echo "check.py agrees"
nice "$py" -I -B figure.py || fail "figure.py stopped with an error"
cmp "$here/figure.svg" figure.svg || fail "the picture differs from figure.svg"
echo "figure.py agrees"
echo "CHECKS PASS"
