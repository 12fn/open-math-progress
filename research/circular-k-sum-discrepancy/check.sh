#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs Python 3.9 or later and g++ with C++17 (a few seconds).
# "sh check.sh all" adds the referee's programs, which also need NumPy
# (about half a minute).
# PYTHON and CXX choose the interpreter and the compiler. path.cpp uses
# bit-count functions of g++ and clang++.
set -eu
py=${PYTHON:-python3}
cxx=${CXX:-g++}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in example hypothesis38 verify loops affine one_sided known; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
for p in exclude path; do
  nice "$cxx" -O3 -std=c++17 $p.cpp -o $p
  nice ./$p > new.out
  diff $p.out new.out
  echo "$p.cpp agrees"
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in optimum words; do
    nice "$cxx" -O3 -std=c++17 $p.cpp -o $p
  done
  nice ./optimum 14 > new.out
  diff optimum.out new.out
  echo "optimum.cpp agrees"
  nice "$py" -B certificates.py > new.out
  diff certificates.out new.out
  echo "certificates.py agrees"
  nice "$py" -B families.py 130 > new.out
  diff families.out new.out
  echo "families.py agrees"
  nice "$py" -B residues.py 40 > new.out
  diff residues.out new.out
  echo "residues.py agrees"
  { nice ./words 30 11 3; nice ./words 34 13 3; nice ./words 36 13 3; } > new.out
  diff words.out new.out
  echo "words.cpp agrees"
  echo "REFEREE PROGRAMS PASS"
fi
