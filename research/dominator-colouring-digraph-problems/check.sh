#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the referee's programs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in reversal check examples extra; do
  nice python3 -B $p.py | diff $p.out -
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in small seven iso9 iso12 trees fam; do
    g++ -std=c++17 -O3 -march=native -o $p $p.cpp
  done
  nice ./small 6 | diff small.out -
  nice ./seven | diff seven.out -
  nice ./iso9 | diff iso9.out -
  nice ./iso12 | diff iso12.out -
  nice ./trees 10 | diff trees.out -
  nice ./fam | diff fam.out -
  nice python3 -B check.py | diff check.out -
  nice python3 -B extra_ref.py | diff extra_ref.out -
  echo "ALL CHECKS PASS"
fi
