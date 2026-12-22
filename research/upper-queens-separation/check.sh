#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the referee's programs, except 24 queens on side 10.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B tiny.py | diff tiny.out -
nice python3 -B brute.py 1 2 3 4 5 6 7 9 11 8,0 | diff brute.out -
g++ -O3 -std=c++17 dense.cpp -o dense
nice ./dense | diff dense.out -
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  # W is the number of 64-bit words per board: 4 allows side 15.
  g++ -O3 -march=native -std=c++17 -DW=4 sq.cpp -o sq
  for a in "3 4" "3 3" "3 2" "5 9" "5 8" "5 7" "7 16" "7 15" "7 14" \
           "9 25" "9 24" "9 23" "11 36" "11 35" "11 34" \
           "13 49" "13 48" "13 47" "15 64" "15 63" "15 62"; do
    nice ./sq $a max 2> /dev/null
  done | diff odd.out -
  g++ -O3 -march=native -std=c++17 sq.cpp -o sq
  for a in "4 4" "4 3" "4 2" "6 9" "6 8" "6 7" "8 16" "8 15" "8 14" "10 25"; do
    nice ./sq $a max 2> /dev/null
  done | diff even.out -
  nice python3 -B repair.py | diff repair.out -
  nice python3 -B tiny_ref.py | diff tiny_ref.out -
  nice python3 -B steps.py
  # About ten minutes more: ./sq 10 24 max   (compare with even-10-24.out)
  echo "ALL CHECKS PASS"
fi
