#!/bin/sh
# Reruns all checks and the figure in a temporary copy, one process at a time, and compares the output with the stored files.
# Less than a minute on one core, 200 MB of memory. Needs a C++17 compiler (CXX selects it) and Python 3.9 or later (PYTHON selects it), standard library only. No network.
# With LOGS set to a directory, the output is written there and nothing is compared.
set -eu
unset PYTHONOPTIMIZE    # it would switch off the assert statements
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
rm figure/tiles.svg figure/tiles.tikz
${CXX:-g++} -O2 -std=c++17 -o boards check/boards.cpp
${CXX:-g++} -O2 -std=c++17 -o count check/count.cpp
finish() {
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$1.log"
        echo "$1: written"
    else
        diff "$root/check/logs/$1.log" new.txt
        echo "$1: output matches"
    fi
}

nice "$py" -B check/bound.py > new.txt
finish bound

# exact values of small boards
: > new.txt
for n in 1 2 3 4 5 6 7 8; do nice ./boards $n $n >> new.txt; done
nice ./boards 9 9 16 >> new.txt
for b in 2 3 4 5 6 7 8 9; do nice ./boards 3 $((3 * b)) $((2 * b - 2)) >> new.txt; done
nice ./boards 6 9 10 >> new.txt
nice ./boards 6 12 14 >> new.txt
nice ./boards 9 12 22 23 lowering >> new.txt
finish boards

# the lemma 5W >= 14r + 9h, step by step
nice ./count exhaust 3 2 > new.txt
for k in 3 4 5 6 7; do for mode in 0 1 2 3 4; do nice ./count games $k 1 300 $mode >> new.txt; done; done
nice ./count games 13 1 60 1 >> new.txt
nice ./count games 13 1 20 2 >> new.txt
nice ./count games 13 1 20 3 >> new.txt
nice ./count games 13 1 60 4 >> new.txt
nice ./count beam 13 1 20 >> new.txt
finish count

nice "$py" -B figure/figure.py > new.txt
cat new.txt
cmp figure/tiles.svg "$root/figure/tiles.svg"
cmp figure/tiles.tikz "$root/figure/tiles.tikz"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
