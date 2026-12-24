#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the logs.
#   sh check/run.sh        everything except two long searches, about two minutes on one core
#   sh check/run.sh all    also N(5,6) = 84 and N(6,6) = 92, several minutes more
# Needs Python 3.10 or later and a C++20 compiler. No packages, no network.
set -eu
mode=${1:-}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compare() { diff "$1" new.log; echo "$1: output matches"; }
for name in certificates maxima brute; do
    nice python3 -I -B $name.py > new.log
    compare $name.log
done
cd referee
for name in lemmas prob; do
    nice python3 -I -B $name.py > new.log
    compare $name.log
done
for name in words cells runs ext adv exact; do
    g++ -O2 -std=c++20 $name.cpp -o $name
done
for name in words cells runs ext adv; do
    nice ./$name > new.log
    compare $name.log
done
{
    for r in 2 3 4; do for k in 2 3 4 5 6 7 8 9 10 11 12 13 14; do nice ./exact $k $r; done; done
    for k in 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do nice ./exact $k 5; done
    for k in 2 3 4; do nice ./exact $k 6; done
} > new.log
compare exact.log
if [ "$mode" = all ]; then
    { nice ./exact 5 6; nice ./exact 6 6; } > new.log
    compare exact6.log
fi
echo "ALL CHECKS PASS"
