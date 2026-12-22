#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.10 or later (a few seconds).
# "sh check.sh all" adds the referee's programs, which need SymPy, and
# compiles brute.cpp if g++ is installed (a few minutes).
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in brute series recursion; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  if command -v g++ > /dev/null; then
    g++ -O2 -std=c++17 -o brute brute.cpp
    nice ./brute 10 > new.out
    diff brute.out new.out
  else
    echo "g++ not found, brute.out is used as shipped"
  fi
  for p in check extra joint; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
  done
  echo "REFEREE PROGRAMS PASS"
fi
