#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs Python 3.10 or later and g++. It covers orders up to eight.
# "sh check.sh all" adds the referee's verification for nine and ten vertices.
# Order ten goes through all 10^8 labelled trees: a few minutes and 1 GB of memory.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in check stress; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
g++ -std=c++17 -O2 -o verify verify.cpp
nice ./verify > new.out
diff verify.out new.out
nice "$py" -B audit/check_ds4.py > new.out
diff audit/check_ds4.out new.out
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  g++ -std=c++17 -O2 -o recheck audit/recheck.cpp
  : > new.out
  for k in 5 6 7 8; do nice ./recheck $k hosts$k p >> new.out; done
  for k in 9 10; do nice ./recheck $k audit/hosts_k$k.txt w >> new.out; done
  diff audit/recheck.out new.out
  echo "ORDERS NINE AND TEN PASS"
fi
