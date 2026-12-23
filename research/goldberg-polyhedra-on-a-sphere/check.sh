#!/bin/sh
# Rerun the checks and draw the picture again in a temporary folder, one process and one thread at a time.
# "sh check.sh" takes a few seconds and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/check.py" "$tmp/goldberg.py" "$tmp/gp21.csv" "$tmp/new.out" "$tmp/figure.py" "$tmp/figure.svg"; rmdir "$tmp"' EXIT
for f in check.py check.out goldberg.py gp21.csv figure.py figure.svg; do [ -f "$here/$f" ] || fail "$f is missing"; done
cp "$here/check.py" "$here/goldberg.py" "$here/gp21.csv" "$here/figure.py" "$tmp" || fail "the files cannot be copied"
cd "$tmp" || fail "no temporary folder"
nice "$py" -E -s -B check.py > new.out || { cat new.out; fail "check.py stopped with an error"; }
diff "$here/check.out" new.out || fail "the output differs from check.out"
echo "check.py agrees"
nice "$py" -I -B figure.py || fail "figure.py stopped with an error"
cmp "$here/figure.svg" figure.svg || fail "the picture differs from figure.svg"
echo "the picture agrees"
echo "CHECKS PASS"
