#!/bin/sh
# Compile chunk6.cpp and run the searches C3 (7 cases) and C4 (21 cases) of the paper, one after the other, in one thread.
# Usage: sh run-chunk6.sh > chunk6.log     (takes about two minutes on one core)
# C3: constant mark of length A, 6A-1 chunks (60 if A = 10). C4: alternating mark of length H, 3B-1 chunks. A branch of C4
# is dropped as soon as one side shows a stretch of at least T = ceil(4(B+1)/7) letters. So "survivors=0" is the statement.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++20 "$here/chunk6.cpp" -o "$tmp/chunk6"
run() {
    nice "$tmp/chunk6" "$@" > "$tmp/out"
    cat "$tmp/out"
    grep -q ' survivors=0$' "$tmp/out" || { echo "FAILED: $*"; exit 1; }
}
for A in 10 11 12 13 14 15 16; do
    n=$((6 * A - 1))
    [ $A -ne 10 ] || n=60
    run c $A $n
done
for B in 20 21 22 23 24 25 26 27 28 29 30 31 32 33; do
    n=$((3 * B - 1))
    T=$(((4 * (B + 1) + 6) / 7))
    run a $B $B $n $T
    [ $((B % 2)) -eq 0 ] || run a $B $((B - 1)) $n $T
done
echo "ALL 28 SEARCHES PASS"
