#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs Python 3.9 or later and g++ with C++17 (a few seconds).
# "sh check.sh all" adds the referee's programs (about three minutes).
# PYTHON and CXX choose the interpreter and the compiler. The programs use
# 128-bit integers, so the compiler must be g++ or clang++.
set -eu
py=${PYTHON:-python3}
cxx=${CXX:-g++}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in example check; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
nice "$cxx" -O3 -std=c++17 exact.cpp -o exact
{ nice ./exact 10 2000000; nice ./exact 11 2000000; } > new.out
diff exact.out new.out
echo "exact.cpp agrees: 35 at n = 10 and 31 at n = 11"
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in most_missing distance_family long_family; do
    nice "$cxx" -O3 -std=c++17 $p.cpp -o $p
  done
  { nice ./most_missing 10 1; nice ./most_missing 11 24; } > new.out
  diff most_missing.out new.out
  echo "most_missing.cpp agrees"
  nice ./distance_family > new.out
  diff distance_family.out new.out
  echo "distance_family.cpp agrees"
  { nice ./long_family 38; nice ./long_family 20 full; } > new.out
  diff long_family.out new.out
  echo "long_family.cpp agrees"
  nice "$py" -B hosts.py > new.out
  diff hosts.out new.out
  echo "hosts.py agrees"
  echo "REFEREE PROGRAMS PASS"
fi
