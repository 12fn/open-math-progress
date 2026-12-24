#!/bin/sh
# Rerun the checks in a temporary folder, one process and one thread, about 25 seconds.
# Needs Python 3.9 or later and a C++ compiler (g++ or CXX=...). PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}; cxx=${CXX:-g++}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/new.out" "$tmp/new.svg" "$tmp/search"; rmdir "$tmp"' EXIT
nice "$py" -I -B "$here/check.py" > "$tmp/new.out" || { cat "$tmp/new.out"; fail "check.py stopped with an error"; }
"$cxx" -O2 -o "$tmp/search" "$here/search.cpp" || fail "search.cpp cannot be compiled"
echo "search.cpp, the 14 finite cases of PROOF.md:" >> "$tmp/new.out"
while read -r a b c n; do nice "$tmp/search" "$a" "$b" "$c" "$n" >> "$tmp/new.out"; done < "$here/cases.txt"
echo "search.cpp, controls:" >> "$tmp/new.out"
for x in "6 6 6 8" "6 6 6 9" "6 6 7 11" "5 7 7 11"; do nice "$tmp/search" $x >> "$tmp/new.out"; done
[ "$(grep -c ': none' "$tmp/new.out")" = 15 ] || fail "a case has the wrong answer"
diff "$here/check.out" "$tmp/new.out" || fail "the output differs from check.out"
echo "check.py and search.cpp agree with check.out"
nice "$py" -I -B "$here/picture.py" > "$tmp/new.svg" || fail "picture.py stopped with an error"
cmp "$here/picture.svg" "$tmp/new.svg" || fail "picture.svg is not the output of picture.py"
echo "CHECKS PASS"
