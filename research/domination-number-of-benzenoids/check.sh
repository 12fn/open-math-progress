#!/bin/sh
# Rerun the checks and the pictures in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes a few seconds and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/check.py" "$tmp/picture.py" "$tmp/new.out" "$tmp/example.svg" "$tmp/labels.svg"; rmdir "$tmp"' EXIT
cp "$here/check.py" "$here/picture.py" "$tmp" || fail "check.py or picture.py is missing"
for f in check.out example.svg labels.svg; do [ -f "$here/$f" ] || fail "$f is missing"; done
cd "$tmp" || fail "no temporary folder"
nice "$py" -I -B check.py > new.out || { cat new.out; fail "check.py stopped with an error"; }
diff "$here/check.out" new.out || fail "the output differs from check.out"
echo "check.py agrees"
nice "$py" -I -B picture.py || fail "picture.py stopped with an error"
for f in example.svg labels.svg; do cmp "$here/$f" "$f" || fail "the picture differs from $f"; done
echo "the pictures agree"
echo "CHECKS PASS"
