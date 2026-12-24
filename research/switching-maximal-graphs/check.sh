#!/bin/sh
# Rerun the checks in a temporary folder, one process and one thread.
# "sh check.sh" takes about 30 seconds and needs only Python 3.10 or later. PYTHON chooses the interpreter.
# "sh check.sh all" also compiles exhaustive.cpp with g++ and runs it (about 25 seconds more).
set -u
py=${PYTHON:-python3}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/check.py" "$tmp/picture.py" "$tmp/new.out" "$tmp/new.svg" "$tmp/ex" "$tmp/ex.out"; rmdir "$tmp"' EXIT
for f in check.py check.out picture.py picture.svg exhaustive.cpp exhaustive.out; do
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
if [ "${1:-}" = all ]; then
    g++ -O2 -o ex "$here/exhaustive.cpp" || fail "exhaustive.cpp does not compile"
    for n in 2 3 4 5 6 7 8; do nice ./ex $n; done > ex.out
    diff "$here/exhaustive.out" ex.out || fail "the output differs from exhaustive.out"
    echo "exhaustive.cpp agrees"
fi
echo "CHECKS PASS"
