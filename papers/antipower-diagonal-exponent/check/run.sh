#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh        about one minute on one core
# Needs Python 3.10 or later and a C++20 compiler. No packages, no network.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compare() {
    if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS/$2"; cp new.txt "$LOGS/$2$1"; echo "$1: written"
    else diff "$1" new.txt; echo "$1: output matches"; fi
}
for name in example numbers brute tree_check; do
    nice python3 -I -B $name.py > new.txt
    compare $name.log ""
done
cd referee
for name in exact mark sieve chk; do g++ -O2 -std=c++20 $name.cpp -o $name; done
{
    for k in 2 3 4 5 6 7 8 9 10; do for r in 2 3 4; do nice ./exact 2 $k $r; done; done
    for k in 2 3 4 5 6; do nice ./exact 2 $k 5; done
    for q in 3 4; do
        for k in 2 3; do nice ./exact $q $k 2; done
        for k in 2 3 4 5; do nice ./exact $q $k 3; done
        for k in 2 3 4; do nice ./exact $q $k 4; done
        nice ./exact $q 2 5
    done
} > new.txt
compare exact.log referee/
{ for n in 10 13 16; do nice ./mark $n; done; } > new.txt
compare mark.log referee/
nice ./sieve > new.txt
compare sieve.log referee/
{
    # Words without any 'bad' window (r different blocks) and without an r-power, r = 64 to 192
    nice ./chk 64 8 21 1 21 1 0 0; nice ./chk 96 16 32 1 32 1 0 0; nice ./chk 128 21 42 1 42 1 0 0
    nice ./chk 192 12 40 2 16 1 0 0
    # Powers only, equal phases: none for F < r-5 and E < r, but one for F = r
    nice ./chk 40 6 39 1 34 1 0 2; nice ./chk 24 4 23 1 18 1 0 2; nice ./chk 40 6 39 1 40 1 0 2
} > new.txt
compare chk.log referee/
for name in sec2 inj arith5 coll cert chk_small; do
    nice python3 -I -B $name.py > new.txt
    compare $name.log referee/
done
nice python3 -I -B sec3.py 1 20000 > new.txt
compare sec3.log referee/
echo "ALL CHECKS PASS"
