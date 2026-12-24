#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare every output with the stored .log file.
#   sh check/run.sh           the proof: computations C1 to C7 of the paper
#   sh check/run.sh isl       the second route for C5 to C7
#   sh check/run.sh referee   the referee's own programs
#   sh check/run.sh all       everything
# Needs a C++20 compiler and Python 3.10 or later. The first part needs the package z3-solver (requirements.txt), the
# second islpy 2026.2.2. Set PYTHON to choose the interpreter, and ISLPY_DIR if islpy is not installed there.
set -eu
mode=${1:-main}
case $mode in main|isl|referee|all) ;; *) echo "unknown option $mode"; exit 2 ;; esac
python=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compare() { diff "$1" new.txt; echo "$1: output matches"; }
run() { log=$1; shift; nice "$@" > new.txt; compare "$log"; }
if [ "$mode" = main ] || [ "$mode" = all ]; then
    for name in small chunks; do g++ -O3 -std=c++20 $name.cpp -o $name; done
    { nice ./small 10 10 0 0; nice ./small 11 30 1 3; } > new.txt
    compare small.log
    run words.log "$python" -B words.py
    run chunks.log ./chunks
    for name in twotests lower tree; do run $name.log "$python" -B $name.py; done
fi
if [ "$mode" = isl ] || [ "$mode" = all ]; then
    cd "$tmp/isl"
    for name in geometry lower flanks; do run $name.log "$python" -B $name.py; done
fi
if [ "$mode" = referee ] || [ "$mode" = all ]; then
    cd "$tmp/referee"
    for name in brute seeds chunks pair geometry lower; do g++ -O2 -std=c++20 $name.cpp -o $name; done
    for k in 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do nice ./brute $k; done > new.txt
    compare brute.log
    for k in 15 25 31 35; do nice ./seeds $k; done > new.txt
    compare seeds.log
    {
        for A in 10 11 12 13 14 15 16; do
            N=$((6 * A - 1)); [ $A = 10 ] && N=60
            nice ./chunks c $A $N
        done
        for B in 20 21 22 23 24 25 26 27 28 29 30 31 32 33; do
            T=$(((4 * (B + 1) + 6) / 7))
            nice ./chunks a $B $B $((3 * B - 1)) $T
            [ $((B % 2)) = 0 ] || nice ./chunks a $B $((B - 1)) $((3 * B - 1)) $T
        done
    } > new.txt
    compare chunks.log
    for k in 31 35; do nice ./pair $k; done > new.txt
    compare pair.log
    run geometry.log ./geometry
    run lower.log ./lower 200
    run params.log "$python" -B params.py
    run local.log "$python" -B local.py
    sh run-chunk6.sh > new.txt; compare chunk6.log
fi
echo "ALL CHECKS PASS ($mode)"
