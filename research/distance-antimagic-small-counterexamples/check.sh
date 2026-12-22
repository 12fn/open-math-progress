#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes a few seconds: the example, the edge list, the inequalities of the hand proof,
# small cases of the constructions, the smallest spans up to 11 elements, and small orders.
# "sh check.sh all" adds the long searches: about half an hour and up to about 1 GB of memory.
# Needs Python 3.9 or later and g++ (or clang++) with 128-bit integers. PYTHON, CC and CXX choose the programs.
set -eu
py=${PYTHON:-python3}
cc=${CC:-gcc}
cxx=${CXX:-g++}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in example bounds constructions audit/brute audit/count; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
opt="-O3 -march=native"
nice "$cxx" $opt spans.cpp -o spans
nice ./spans 11 200 > new.out
diff spans.out new.out
echo "spans.cpp agrees: smallest spans of 2 to 11 elements"
nice "$cxx" $opt audit/search3.cpp -o search3
grep -v '^4 ' audit/brute.out | cut -d' ' -f1-3 > old.out
{ nice ./search3 5 4 16; nice ./search3 6 5 18; nice ./search3 7 6 22; } |
  sed -n 's/^n=\([0-9]*\) L=\([0-9]*\) .*reflection)=\([0-9]*\).*/\1 \2 \3/p' > new.out
diff old.out new.out
echo "search3.cpp agrees with plain enumeration for 5, 6 and 7 elements"
nice "$cc" $opt orders/smallorders.c -o smallorders
nice ./smallorders 8 > new.out
head -n 8 orders/smallorders.out | diff - new.out
nice "$cxx" $opt audit/orders.cpp -o orders2
nice ./orders2 9 > new.out
head -n 8 audit/orders.out | diff - new.out
echo "both programs for small orders agree up to order 8 and 9"
echo "SHORT CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  nice ./spans 13 200 > new.out
  diff spans13.out new.out
  echo "spans.cpp agrees: smallest spans of 2 to 13 elements"
  nice "$cc" $opt search1.c -o search1
  nice ./search1 14 104 > new.out
  diff search1.out new.out
  echo "search1.c agrees: no 14 elements with span at most 104"
  nice "$cxx" $opt search2.cpp -o search2
  nice ./search2 13 104 > new.out
  diff search2.out new.out
  echo "search2.cpp agrees: no labels for the graph with 104 vertices"
  nice ./search3 14 13 105 > new.out
  diff audit/search14.out new.out
  echo "search3.cpp agrees: the smallest span of 14 elements is 105"
  nice ./search3 15 106 119 > new.out
  diff audit/search15.out new.out
  echo "search3.cpp agrees: no 15 elements with span at most 119"
  nice ./smallorders 10 > new.out
  diff orders/smallorders.out new.out
  nice "$cc" $opt orders/order11.c -o order11
  nice ./order11 > new.out 2> /dev/null
  diff orders/order11.out new.out
  nice ./orders2 11 > new.out
  diff audit/orders.out new.out
  echo "both programs agree: no counterexample of order at most 11"
  echo "LONG SEARCHES PASS"
fi
