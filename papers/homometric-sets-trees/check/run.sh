#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh         about ten seconds on one core
#   sh check/run.sh long    also the second computation of the table and the referee's programs, about a minute
# Needs Python 3.10 or later and a C++17 compiler (g++). The long version also needs numpy. No network.
# PYTHON selects the Python program. With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compare() {
    if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS/$2"; cp new.txt "$LOGS/$2$1"; echo "$2$1: written"
    else diff "$1" new.txt; echo "$2$1: output matches"; fi
}
for name in example numbers sixleg table; do
    nice "$py" -I -B $name.py > new.txt
    compare $name.log ""
done
nice "$py" -I -B construct.py > witnesses.jsonl
nice "$py" -I -B verify.py < witnesses.jsonl > new.txt
compare verify.log ""
nice g++ -O2 -std=c++17 exact.cpp -o exact
nice ./exact > new.txt
compare exact.log ""
cmp optima.tsv data/optima.tsv
echo "data/optima.tsv: reproduced"
if [ "${1:-}" = long ]; then
    nice "$py" -I -B optima2.py > new.txt
    compare optima2.log ""
    cd referee
    for name in identity run_trees exact; do
        nice "$py" -B $name.py > new.txt
        compare $name.log referee/
    done
fi
echo "ALL CHECKS PASS"
