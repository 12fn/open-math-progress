#!/bin/bash
# Independent audit only. No network or supplied executable code.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -v 1800000
build=$(mktemp -d "$PWD/tmp.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
for unit in cyclic columns flags planes marking; do
    g++ -std=c++17 -O3 -Wall -Wextra "$unit.cpp" -o "$build/$unit"
done
python3 witnesses.py > witnesses.log
"$build/cyclic" > cyclic.log
"$build/columns" < ../certificates/rank.txt > columns.log
echo '11 7 1 1 1 0 0 0 0' | "$build/columns" > changed-weight.log
python3 lower.py > lower.log
python3 estimates.py > estimates.log
"$build/flags" > flags.log
"$build/marking" > marking.log
# Up to four single-threaded jobs. Each log range is disjoint.
"$build/planes" 76 512 > planes.log & a=$!
"$build/planes" 513 765 > planes2.log & b=$!
"$build/planes" 766 908 > planes3.log & c=$!
"$build/planes" 909 1024 > planes4.log & d=$!
wait "$a"
wait "$b"
wait "$c"
wait "$d"
python3 coverage.py | tee coverage.log
