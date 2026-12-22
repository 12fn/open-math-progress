#!/bin/sh
# Rerun every check in a temporary copy, one process at a time.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B check.py > new.out
diff check.out new.out
python3 -B ratios.py > new.out
diff ratios.out new.out
cd audit
g++ -std=c++17 -O3 rows.cpp -o rows
nice ./rows > rows.tsv
nice python3 -B audit.py
nice python3 -B limits.py
echo "ALL CHECKS PASS"
