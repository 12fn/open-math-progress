#!/bin/sh
# Rerun the checks in a temporary folder, one process and one thread.
# "sh check.sh" takes about four seconds and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/check.py" "$tmp/figure.py" "$tmp/new.out" "$tmp/new.svg"; rmdir "$tmp"' EXIT
for f in check.py check.out figure.py figure.svg; do [ -f "$here/$f" ] || fail "$f is missing"; done
cp "$here/check.py" "$here/figure.py" "$tmp" || fail "the programs cannot be copied"
cd "$tmp" || fail "no temporary folder"
nice "$py" -I -B check.py > new.out || { cat new.out; fail "check.py stopped with an error"; }
diff "$here/check.out" new.out || fail "the output differs from check.out"
echo "check.py agrees"
nice "$py" -I -B figure.py > new.svg || fail "figure.py stopped with an error"
cmp "$here/figure.svg" new.svg || fail "the picture differs from figure.svg"
echo "figure.py agrees"
echo "CHECKS PASS"
