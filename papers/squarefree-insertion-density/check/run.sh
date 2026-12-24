#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the logs.
#   sh check/run.sh        everything the proofs need, and the exact values up to k = 200: about one minute on one core
#   sh check/run.sh all    also upper.py and all exact values: about ten minutes in total
# Needs Python 3.8 or later and a C++17 compiler. No packages, no network.
set -eu
mode=${1:-}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
py() { nice python3 -I -B "$@"; }
build() { ${CXX:-g++} -O2 -std=c++17 "$1.cpp" -o "$(basename "$1").bin"; }
compare() { diff "$1" new.log; echo "$1: output matches"; }

py blocks.py > new.log;                      compare blocks.log
build upper;                                 nice ./upper.bin > new.log;             compare upper.log
build lower;                                 nice ./lower.bin blocks.txt > new.log;  compare lower.log
py lower.py blocks.txt > new.log;            compare lower_py.log
py mutations.py ./lower.bin ./upper.bin > new.log;  compare mutations.log
build prefix/upper80;                        nice ./upper80.bin > new.log;           compare prefix/upper80.log
py prefix/upper80.py > new.log;              compare prefix/upper80.log
build referee/lower_all;                     nice ./lower_all.bin referee/pieces.txt > new.log;  compare referee/lower_all.log
nice ./lower_all.bin referee/pieces.txt deep > new.log;  compare referee/lower_deep.log
{ nice ./upper.bin 45 11 260 130; nice ./upper.bin 45 11 300 150; } > new.log;  compare windows.log
build brute;                                 nice ./brute.bin 45 > new.log;          compare brute.log
py values.py exact.log brute.log > new.log;  compare values.log
build exact
if [ "$mode" = all ]; then
    nice ./exact.bin 357 59 > new.log;       compare exact.log
    py upper.py > new.log;                   compare upper_py.log
else
    nice ./exact.bin 200 59 > new.log
    head -n 199 exact.log | diff - new.log;  echo "exact.log: output matches up to k = 200"
fi
echo "ALL CHECKS PASS"
