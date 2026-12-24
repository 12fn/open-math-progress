#!/bin/sh
# Theorem 7 (the corrected shapes for gravity): compile and run the two interval programs, compute the digits of Table 2, compare with the logs.
# About 15 seconds on one core. Needs g++ (C++17) on a processor with IEEE double arithmetic, and Python 3.10 or later with mpmath.
# PYTHON and CXX select the programs. With LOGS set to a directory, the output is written there instead of being compared.
set -eu
unset PYTHONOPTIMIZE    # it would switch off the assert statements
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
py=${PYTHON:-python3}
cxx=${CXX:-g++}
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$cxx" -std=c++17 -O2 -frounding-math -ffp-contract=off "$root/check/shapes/polar.cpp" -o "$tmp/polar"
"$cxx" -std=c++17 -O2 -ffp-contract=off "$root/check/shapes/plane.cpp" -o "$tmp/plane"
nice "$tmp/polar" > "$tmp/polar.txt" || { cat "$tmp/polar.txt"; exit 1; }
nice "$tmp/plane" > "$tmp/plane.txt" || { cat "$tmp/plane.txt"; exit 1; }
nice "$py" -B "$root/check/shapes/digits.py" > "$tmp/digits.txt"
for name in polar plane digits; do
    if [ -n "${LOGS:-}" ]; then
        cp "$tmp/$name.txt" "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" "$tmp/$name.txt"
        echo "$name: output matches"
    fi
done
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL SHAPES CHECKED"; fi
