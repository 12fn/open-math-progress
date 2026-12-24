#!/bin/sh
# Run the checks, one process at a time, in a temporary folder, and compare the output with the stored files in logs/.
#   sh check/run.sh         about 70 seconds on one core. Everything that the theorems need, with at least one program for each part,
#                           and with both programs for n <= 45 and for the bounds "for all n >= n0"
#   sh check/run.sh full    also the exact polynomials up to n = 75 and the second program for the grid: about 1 minute more
# Needs g++ with C++17 and a long double with a 64-bit mantissa (x86), and Python 3.9 or later with mpmath and numpy. No network.
# PYTHON selects the Python program. With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE CDPATH
py=${PYTHON:-python3}
case "${1:-}" in ""|full) ;; *) echo "usage: run.sh [full]"; exit 2;; esac
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp/check"
compare() {
    if [ -n "${LOGS:-}" ]; then cp "$tmp/new" "$LOGS/$1"; echo "$1: written"
    else diff "$root/check/logs/$1" "$tmp/new"; echo "$1: output matches"; fi
}
g++ -O2 -std=c++17 -frounding-math -o "$tmp/grid" grid.cpp
g++ -O2 -std=c++17 -o "$tmp/grid2" second/grid.cpp

echo "== n <= 11: exact polynomials, both programs"
nice "$py" exact.py small > "$tmp/new"; compare exact-small.log
nice "$py" second/sturm.py > "$tmp/new"; compare sturm.log
echo "== n = 11..45: exact polynomials"
nice "$py" exact.py 11 45 > "$tmp/new"; compare exact-45.log
echo "== 11 <= n < n0(x): the grid, and n = 13..59 for x > 8.4"
nice "$tmp/grid" 0.00026 0.5 > "$tmp/new"; compare grid.log
nice "$py" second/pieces.py > "$tmp/new"; compare pieces.log
echo "== all n >= n0(x), both programs"
nice "$py" regions.py > "$tmp/new"; compare regions.log
nice "$py" second/regions.py > "$tmp/new"; compare regions-second.log
echo "== the constants of the hand proof"
nice "$py" hand.py > "$tmp/new"; compare hand.log
echo "== tests of the lemmas, the example, and the figure (not a part of the proof)"
nice "$py" lemmas.py > "$tmp/new"; compare lemmas.log
nice "$py" example.py > "$tmp/new"; compare example.log
rm ../figure/covariance.svg ../figure/covariance.tikz ../figure/data.txt      # copies in the temporary folder
nice "$py" ../figure/figure.py > "$tmp/new"
for f in covariance.svg covariance.tikz data.txt; do cmp "../figure/$f" "$root/figure/$f"; done
echo "figure: reproduced"
if [ "${1:-}" = full ]; then
    echo "== n = 11..75: exact polynomials"
    nice "$py" exact.py 11 75 > "$tmp/new"; compare exact-75.log
    echo "== 76 <= n < n0(x): the grid, second program"
    nice "$tmp/grid2" > "$tmp/new"; compare grid-second.log
fi
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; elif [ "${1:-}" = full ]; then echo "ALL CHECKS PASS (full)"; else echo "ALL CHECKS PASS"; fi
