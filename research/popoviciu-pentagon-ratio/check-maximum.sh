#!/bin/sh
# Repeat the computer part of MAXIMUM.md, one process and one thread. Needs a C++ compiler (CXX, default g++).
#   sh check-maximum.sh            the first program, about 6 minutes
#   sh check-maximum.sh second     the second program, about 11 minutes
set -u
fail() { echo "CHECK FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
name=${1:-maximum}
case $name in
    maximum) parts="A gap1 B gap2 C1 C2 errors"; flags="-O2 -frounding-math -ffp-contract=off" ;;
    second) parts="A B C1 C2 C3 errors"; flags="-O3" ;;
    *) fail "unknown program $name" ;;
esac
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'rm -f "$tmp/prog" "$tmp/new.out"; rmdir "$tmp"' EXIT
${CXX:-g++} $flags -o "$tmp/prog" "$here/$name.cpp" || fail "$name.cpp does not compile"
for p in $parts; do
    nice "$tmp/prog" "$p" >> "$tmp/new.out" || { cat "$tmp/new.out"; fail "part $p"; }
done
diff "$here/$name.out" "$tmp/new.out" || fail "the output differs from $name.out"
echo "MAXIMUM CHECK PASSED"
