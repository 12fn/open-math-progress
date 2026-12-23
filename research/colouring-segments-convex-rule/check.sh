#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes a few seconds: the ten-point example, the sets for n = 10 to 44,
# and all order types with up to 8 points by two programs.
# "sh check.sh all" adds the 158,830 order types with 9 points, again by two programs (about two minutes).
# Needs Python 3.9 or later and g++ (or clang++) with C++17. PYTHON and CXX choose the programs.
set -eu
py=${PYTHON:-python3}
cxx=${CXX:-g++}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in example construction; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
nice "$py" -B figure.py > new.out
diff figure.svg new.out
echo "figure.svg agrees with the colour table"
nice "$cxx" -O3 -std=c++17 ordertypes.cpp -o ordertypes
nice "$cxx" -O3 -std=c++17 audit/chi.cpp -o chi
{ nice ./ordertypes points points-grid.txt; nice ./ordertypes points points-nonagon.txt; } > new.out
diff tenpoints.out new.out
for f in points-grid.txt points-nonagon.txt; do { echo 10; cat $f; } | nice ./chi pts; done > new.out
diff audit/tenpoints.out new.out
echo "both programs: the least number of colours is 6 for both ten-point sets"
nice ./ordertypes 8 > new.out
grep -B99 '^8 points' ordertypes.out > old.out
sed -n '/^8 points/,/^9 points/p' ordertypes.out | sed '1d;$d' >> old.out
diff old.out new.out
for n in 4 5 6 7 8; do nice ./chi $n; done > new.out
sed '/^n=9/,$d' audit/chi.out | diff - new.out
echo "both programs: the rule is right for all order types with 4 to 8 points"
cd audit
nice "$py" -B seg_check.py > new.out
diff seg_check.out new.out
nice "$py" -B alln.py > new.out
diff alln.out new.out
cd ..
echo "the referee's Python programs agree"
echo "SHORT CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  nice ./ordertypes 9 > new.out
  diff ordertypes.out new.out
  echo "ordertypes.cpp agrees: the rule is right for all order types with 9 points"
  nice ./chi 9 > new.out
  sed -n '/^n=9/,$p' audit/chi.out | diff - new.out
  echo "chi.cpp agrees: the rule is right for all order types with 9 points"
  echo "LONG CHECKS PASS"
fi
