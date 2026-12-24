#!/bin/sh
# Run all checks, one process at a time, in a temporary folder, and compare the output with the stored files in logs/.
#   sh check/run.sh         under a minute on one core: the analytic certificate with both programs, and a sample of the finite part
#                           (the median for all k; the mode for k = 2..60 and k = 199), the constants, exact tests and the figures
#   sh check/run.sh full    also the whole finite part with both programs and a longer scan: about 8 minutes more
# Needs g++ with C++17 and a long double with a 64-bit mantissa (x86), and Python 3.9 or later with sympy, mpmath and numpy. No network.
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
g++ -O2 -std=c++17 -o "$tmp/first" finite.cpp
g++ -O2 -std=c++17 -o "$tmp/second" second/finite.cpp

echo "== analytic part, first program"
nice "$py" certify.py > "$tmp/new"; compare certify.log
echo "== analytic part, second program"
nice "$py" second/analytic.py > "$tmp/new"; compare analytic-second.log
echo "== finite part: the median completely, the mode for a sample"
{ nice "$tmp/first" D 2 59; nice "$tmp/first" M 2 60; nice "$tmp/first" M 199 199; } > "$tmp/new"; compare finite-sample.log
{ nice "$tmp/second" D 2 59; nice "$tmp/second" M 2 60; } > "$tmp/new"; compare finite-sample-second.log
echo "== thresholds below the stated range"
nice "$tmp/first" T D 2 59 > "$tmp/new"; compare thresholds-median.log
nice "$tmp/first" T M 2 90 > "$tmp/new"; compare thresholds-mode.log
echo "== constants, a test of the remainder, and exact arithmetic (not a part of the proof)"
nice "$py" constants.py > "$tmp/new"; compare constants.log
nice "$py" remainder.py > "$tmp/new"; compare remainder.log
nice "$py" exact.py > "$tmp/new"; compare exact.log
echo "== figures"
nice "$py" ../figure/figure.py > "$tmp/new"
cmp ../figure/groups.svg "$root/figure/groups.svg"
cmp ../figure/thresholds.tikz "$root/figure/thresholds.tikz"
echo "figures: reproduced"
if [ "${1:-}" = full ]; then
    echo "== the whole finite part, first program (about 3 minutes)"
    { nice "$tmp/first" D 2 59; nice "$tmp/first" M 2 130; nice "$tmp/first" M 131 170; nice "$tmp/first" M 171 199; } > "$tmp/new"; compare finite.log
    echo "== the whole finite part, second program (about 5 minutes)"
    { nice "$tmp/second" D 2 59; nice "$tmp/second" M 2 130; nice "$tmp/second" M 131 170; nice "$tmp/second" M 171 199; } > "$tmp/new"; compare finite-second.log
    echo "== the longer scan"
    nice "$py" exact.py full > "$tmp/new"; compare exact-full.log
fi
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; elif [ "${1:-}" = full ]; then echo "ALL CHECKS PASS (full)"; else echo "ALL CHECKS PASS (sample of the finite part)"; fi
