#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare every output with the stored .log file.
#   sh check/run.sh           everything the proof uses, both sets of programs (about half a minute on one core)
#   sh check/run.sh mutants   the tests with deliberately wrong formulas (about 20 minutes)
# Needs a C++17 compiler and Python 3.10 or later. No packages, no network.
set -eu
mode=${1:-main}
case $mode in main|mutants) ;; *) echo "unknown option $mode"; exit 2 ;; esac
python=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compile() { g++ -std=c++17 -O2 -ftrapv -I"$tmp" "$1.cpp" -o "$1"; }
run() { log=$1; shift; nice "$@" > new.txt; diff "$log" new.txt; echo "$log: output matches"; }
if [ "$mode" = main ]; then
    run small.log "$python" -B small.py
    compile verify; run verify.log ./verify
    run paper.log "$python" -B paper.py
    cd referee
    for name in uniform lemma direct; do compile $name; done
    run uniform.log ./uniform
    run lemma.log ./lemma
    run direct.log ./direct 2 26
    run k3chk.log "$python" -B k3chk.py
else
    cd referee
    for name in uniform direct; do compile $name; done
    for i in 1 2 3 4 5 6 7 8 9 10 11 12; do
        echo "U: $(nice ./uniform $i | tail -n 1)"
        echo "G: direct mismatches k4..13: $(nice ./direct 4 13 $i | sed 's/.*mismatches=\([0-9]*\).*/\1/' | awk '{s+=$1} END {print s}')"
    done > new.txt
    diff mutants/by-hand.log new.txt; echo "by-hand.log: output matches"
    cd mutants
    sites=$("$python" -B gen.py | sed 's/ sites//')
    for name in verify_mut direct_mut; do compile $name; done
    run verifier.log ./verify_mut -1 "$sites"
    echo "$sites" > sites; run game.log ./direct_mut < sites
    run compare.log "$python" -B cmp.py
fi
echo "ALL CHECKS PASS ($mode)"
