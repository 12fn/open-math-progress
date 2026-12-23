#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes a few seconds and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/check.py" "$tmp/check.out" "$tmp/new.out"; rmdir "$tmp"' EXIT
cp "$here/check.py" "$here/check.out" "$tmp" || fail "check.py or check.out is missing"
cd "$tmp" || fail "no temporary folder"
nice "$py" -I -B check.py > new.out || { cat new.out; fail "check.py stopped with an error"; }
diff check.out new.out || fail "the output differs from check.out"
echo "check.py agrees"
echo "CHECKS PASS"
