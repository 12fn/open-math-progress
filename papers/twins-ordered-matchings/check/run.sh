#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh        well under two minutes on one core, less than 1 GB of memory
# Needs Python 3.10 or later and a C++17 compiler (g++). No packages, no network.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compare() {
    if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS/$2"; cp new.txt "$LOGS/$2$1"; echo "$2$1: written"
    else diff "$1" new.txt; echo "$2$1: output matches"; fi
}
for name in example twelve numbers lemmas; do
    nice python3 -I -B $name.py > new.txt
    compare $name.log ""
done
nice g++ -O2 -std=c++17 small.cpp -o small
nice ./small > new.txt
compare small.log ""
cd referee
for name in greedy dense thin small; do
    nice python3 -I -B $name.py > new.txt
    compare $name.log referee/
done
nice g++ -O2 -std=c++17 extend.cpp -o extend
{ nice ./extend 2 2 6 3000000; nice ./extend 3 2 5 3000000; nice ./extend 4 2 3 1500000; } > new.txt
compare extend.log referee/
echo "ALL CHECKS PASS"
