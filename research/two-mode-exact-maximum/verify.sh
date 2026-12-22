#!/bin/bash
# Runs the checks, see README.md.   usage: bash verify.sh [PYTHON]
# PYTHON is optional: a Python with numpy and mpmath, for two of the referee's programs.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
skipped=0

echo "== example of the README"
python3 checks/picture.py | tail -n 1

echo "== rule of Theorem 1"
python3 checks/crosscheck.py
python3 checks/examples.py > "$tmp/examples.txt"
cmp "$tmp/examples.txt" checks/examples.txt
echo "five examples reproduced"

echo "== Proposition 4, all connected networks at 57 pairs of sizes"
python3 checks/exhaustive.py > "$tmp/small.txt"
cmp "$tmp/small.txt" checks/small.txt
echo "57 winners reproduced"
python3 checks/exhaustive.py 7 2 > "$tmp/72.txt"
grep -q '^7 2 1030 (15, 113) ' "$tmp/72.txt"
echo "at (7,2) the winner is the balanced tree"

echo "== Theorem E, finite part"
python3 checks/three_rows_check.py
if command -v g++ > /dev/null; then
  g++ -O2 -std=c++17 -pthread checks/three_rows.cpp -o "$tmp/three_rows"
  "$tmp/three_rows" 4 "$tmp/three_rows.txt" | tee "$tmp/three_rows.log"
  grep -q '^sizes 7..26: 4190107 other connected graphs' "$tmp/three_rows.log"
  grep -q '^sizes 27..299: 198919297 graphs with w01+w02>=2' "$tmp/three_rows.log"
  grep -q '^sizes 7..1200: 6495028 paths' "$tmp/three_rows.log"
  cmp "$tmp/three_rows.txt" checks/three_rows.txt
  echo "list of winners for n = 7 to 1200 reproduced"
else
  echo "SKIPPED: three_rows.cpp, because no g++ was found. The finite part of Theorem E was NOT checked."
  skipped=1
fi

echo "== referee's programs"
if [ $# -ge 1 ]; then
  for a in "2 1 32" "3 1 12" "4 1 6" "5 1 4" "6 1 3"; do
    "$1" audit-opus/small_enum.py $a
  done > "$tmp/own.txt"
  "$1" audit-opus/compare_small.py checks/small.txt "$tmp/own.txt" | tee "$tmp/cmp.txt"
  grep -qx 'compared 57 bad 0' "$tmp/cmp.txt"
  "$1" audit-opus/thm3.py 200 2000 | tee "$tmp/thm3.txt"
  test "$(grep -c 'mismatches 0' "$tmp/thm3.txt")" = 2
else
  echo "SKIPPED: small_enum.py, compare_small.py and thm3.py. Give a Python with numpy and mpmath to run them."
fi
echo "NOT RUN by this script: large_n.py, thm2.py, local_search.py, ext_check.py and ext_m3.py in audit-opus. They are tests without a pass or fail result, or repeat a check above."

if [ $skipped = 0 ]; then
  echo "ALL REQUIRED CHECKS PASSED. The proofs themselves are on paper and are not checked by a computer."
else
  echo "THE CHECKS THAT RAN HAVE PASSED, but a required step was skipped, see above."
fi
