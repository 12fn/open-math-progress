#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh         a few seconds on one core
#   sh check/run.sh long    also the larger ranges, the gcd, the referee's programs and a floating-point search, under a minute
# Needs Python 3.9 or later and a C++17 compiler (g++). The long version also needs sympy and numpy. No network.
# PYTHON selects the Python program. With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
run() {     # name of the log, then the command
    log=$1; shift
    nice "$@" > new.txt
    if [ -n "${LOGS:-}" ]; then mkdir -p "$(dirname "$LOGS/$log")"; cp new.txt "$LOGS/$log"; echo "$log: written"
    else diff "$log" new.txt; echo "$log: output matches"; fi
}
for name in example formula singular lemma; do run $name.log "$py" $name.py; done
for name in criterion totals; do nice g++ -O2 -std=c++17 -o $name $name.cpp; run $name.log ./$name; done
if [ "${1:-}" = long ]; then
    run gcd.log "$py" gcd.py
    run lemma-long.log "$py" lemma.py 12 16
    run totals-long.log ./totals 16 9
    run realzeros.log "$py" realzeros.py
    nice g++ -O2 -std=c++17 -o referee-totals referee/totals.cpp
    run referee/totals.log ./referee-totals
    for name in definition symbolic corrections char3; do run referee/$name.log "$py" referee/$name.py; done
fi
echo "ALL CHECKS PASS"
