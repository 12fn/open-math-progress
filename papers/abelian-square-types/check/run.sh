#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh        about half a minute on one core
# Needs Python 3.10 or later and a C compiler. No packages, no network.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
compare() {
    if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS/$2"; cp new.txt "$LOGS/$2$1"; echo "$2$1: written"
    else diff "$1" new.txt; echo "$2$1: output matches"; fi
}
cc -O2 count.c -o count -lm
for name in example construct transfer numbers; do
    nice python3 -I -B $name.py > new.txt
    compare $name.log ""
done
for k in 1 2 3 4 5 6 7; do
    nice python3 -I -B construct.py word $k > word$k.txt
    nice ./count < word$k.txt
done > new.txt
compare count.log ""
cd referee
cc -O2 count.c -o count
cc -O2 maxima.c -o maxima
for name in construct transfer; do
    nice python3 -I -B $name.py > new.txt
    compare $name.log referee/
done
for k in 1 2 3 4 5 6 7; do nice ./count ../word$k.txt; done > new.txt
compare count.log referee/
nice ./maxima 24 > new.txt
compare maxima.log referee/
echo "ALL CHECKS PASS"
