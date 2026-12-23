#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes about 15 seconds: all numbers up to 30,000,000 and the constants of the proof.
# "sh check.sh all" adds the sums of three terms up to 16,000,000,000 (about 10 seconds more, 2 GB of memory).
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
nice "$py" -B check.py > new.out
diff check.out new.out
echo "check.py agrees"
nice "$cxx" -O3 -std=c++17 audit/three.cpp -o three
nice ./three 30000000 > new.out
diff audit/three.out new.out
echo "three.cpp agrees: three terms are enough up to 30,000,000 except for twelve numbers"
if [ "${1:-}" = "all" ]; then
  nice ./three 16000000000 > new.out
  diff audit/three-long.out new.out
  echo "three.cpp agrees: the same twelve numbers up to 16,000,000,000"
fi
echo "CHECKS PASS"
