#!/bin/sh
# Rerun the checks in a temporary folder, one process and one thread.
# "sh check.sh" takes a few seconds and needs only Python 3.9 or later.
# PYTHON chooses the interpreter. The Lean proof is checked separately, see lean/README.md.
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/check.py" "$tmp/picture.py" "$tmp/new.out" "$tmp/new.svg"; rmdir "$tmp"' EXIT
for f in check.py check.out picture.py picture.svg; do
    [ -f "$here/$f" ] || fail "$f is missing"
done
cp "$here/check.py" "$here/picture.py" "$tmp" || fail "the programs cannot be copied"
cd "$tmp" || fail "no temporary folder"
nice "$py" -I -B check.py > new.out || { cat new.out; fail "check.py stopped with an error"; }
diff "$here/check.out" new.out || fail "the output differs from check.out"
echo "check.py agrees"
nice "$py" -I -B picture.py > new.svg || fail "picture.py stopped with an error"
cmp "$here/picture.svg" new.svg || fail "picture.svg is not the output of picture.py"
echo "picture.svg agrees"
echo "CHECKS PASS"
