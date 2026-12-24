#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare every output with the stored .log file.
#   sh check/run.sh           everything the proofs need, each part with two programs, and small examples: under two minutes
#   sh check/run.sh referee   the referee's own programs, shortened: under two minutes, needs numpy
#   sh check/run.sh all       everything, with the referee's long runs: about ten minutes
# Needs Python 3.10 or later and a C++17 compiler. No network.
set -eu
mode=${1:-main}
case $mode in main|referee|all) ;; *) echo "unknown option $mode"; exit 2 ;; esac
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
build() { ${CXX:-g++} -O2 -std=c++17 "$1.cpp" -o "$1.bin"; }
compare() { diff "$1" new.txt; echo "$1: output matches"; }
run() { log=$1; shift; nice "$@" > new.txt; compare "$log"; }

if [ "$mode" != referee ]; then
    run example.log python3 -I -B example.py
    run flank.log python3 -I -B flank.py
    run lower.log python3 -I -B lower.py
    run upper.log python3 -I -B upper.py
    build verify
    run verify.log ./verify.bin
    run brute.log python3 -I -B brute.py
    run mutations.log python3 -I -B mutations.py ./verify.bin
fi
if [ "$mode" != main ]; then
    cd referee
    build small
    build lower
    nice ./small.bin 7 3 26 26 words26.txt > /dev/null
    for name in claim1 lower_ref upper_ref cover ownlist; do run $name.log python3 -B $name.py; done
    if [ "$mode" = all ]; then
        run lower.log ./lower.bin
        run small.log ./small.bin 7 3 46
    else
        nice ./lower.bin quick > new.txt
        head -n 3 lower.log | diff - new.txt;  echo "lower.log: output matches, factor images only"
        nice ./small.bin 7 3 36 > new.txt
        head -n 36 small.log | diff - new.txt; echo "small.log: output matches up to n = 36"
    fi
fi
echo "ALL CHECKS PASS ($mode)"
