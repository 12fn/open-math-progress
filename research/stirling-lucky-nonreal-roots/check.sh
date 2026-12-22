#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs Python 3.9 or later. If g++ is installed it also
# recomputes all rows up to order 25 twice (up to 1 GB of memory).
# "sh check.sh all" adds the referee's other programs, which need NumPy,
# SymPy and mpmath (about a minute and a half).
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
run() { # program, saved output
  nice "$py" -B "$1" > new.out
  diff "$2" new.out
}
# Compare numbers up to rounding, all other words exactly.
close() {
  nice "$py" -B - "$1" "$2" <<'PY'
from sys import argv
a, b = (open(f).read().split() for f in argv[1:])
assert len(a) == len(b), argv[1]
for x, y in zip(a, b):
    if x != y:
        assert abs(float(x)-float(y)) <= 1e-6*(1+abs(float(x))), (argv[1], x, y)
PY
}
run example.py example.txt
run prefix.py certificate.txt
run roots.py counts.txt
run raw.py raw.txt
run histories.py histories.txt
nice "$py" -B spill.py 15 > new.out
head -n 15 rows.txt | diff - new.out
if command -v g++ > /dev/null; then
  g++ -O2 -std=c++17 -o extend extend.cpp
  nice ./extend > new.out
  diff rows.txt new.out
else
  echo "g++ not found: rows 16 to 25 are used as shipped"
fi
echo "MAIN CHECKS PASS"
cd audit
if command -v g++ > /dev/null; then
  g++ -O2 -std=c++17 -o my_dp my_dp.cpp
  n=1
  : > new.out
  while [ $n -le 25 ]; do
    nice ./my_dp $n >> new.out 2> /dev/null
    n=$((n+1))
  done
  diff rows_mine.txt new.out
fi
# The referee's rows also list the coefficient of q^0, which is 0.
sed 's/^\([0-9]*\) 0 /\1 /' rows_mine.txt | diff ../rows.txt -
run brute.py brute.txt
run ineq.py ineq.txt
echo "REFEREE EXACT CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  run sturm.py sturm.txt
  for p in limit sim couple; do
    nice "$py" -B $p.py > new.out
    close $p.txt new.out
  done
  echo "REFEREE NUMERICAL CHECKS PASS"
fi
