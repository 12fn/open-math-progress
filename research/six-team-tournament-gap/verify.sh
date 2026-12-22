#!/bin/bash
# Runs every check on this page. Needs bash, g++ with C++17 and 128-bit integers, and Python 3.
# About five minutes and 1.1 GB of memory. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
here=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

echo "== three-pairs example and all metrics with distances 1 and 2"
g++ -std=c++17 -O3 -Wall -Wextra -pthread small_metrics.cpp -o "$work/small_metrics"
"$work/small_metrics" three-pairs.txt

echo "== rebuilding the certificate"
./rebuild_packing.sh "$work"

echo "== checking the certificate"
cp -r check.cpp sharp.py mutate.py witness.txt lean "$work/"
cd "$work"
g++ -std=c++17 -O3 -Wall -Wextra check.cpp -o check
./check witness.txt < packing.txt
python3 -B sharp.py
python3 -B mutate.py
python3 -B lean/make_basis.py > /dev/null
cmp lean/Basis.lean "$here/lean/Basis.lean"
echo "Basis.lean rebuilt, identical."

echo "== Lean"
bash "$here/lean/run.sh"
echo "ALL CHECKS PASSED"
