#!/bin/sh
# Reruns all checks and the figure in a temporary copy, one process at a time, and compares the output with the stored files.
# About a minute on one core and 200 MB. Needs Python 3.10 or later (standard library only) and a C++17 compiler. No network.
#   sh check/run.sh         the checks
#   sh check/run.sh long    also the long searches: about ten minutes and 1.2 GB
# PYTHON and CXX select the programs. With LOGS set to a directory, the output is written there and nothing is compared.
set -eu
unset PYTHONOPTIMIZE    # it would switch off the assert statements
py=${PYTHON:-python3}
mode=${1:-short}
case $mode in short|long) ;; *) echo "usage: sh check/run.sh [long]" >&2; exit 2 ;; esac
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/paper"
cp -R "$root/check" "$root/figure" "$root/README.md" "$tmp"
cp "$root/paper/paper.tex" "$tmp/paper"
cd "$tmp"
rm figure/scheme.svg figure/scheme.tikz
"${CXX:-c++}" -O2 -std=c++17 -o search check/search.cpp

finish() {  # name of the log
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$1.log"
        echo "$1: written"
    else
        diff "$root/check/logs/$1.log" new.txt
        echo "$1: output matches"
    fi
}
searches() {  # one search for each line of the input
    : > new.txt
    while read -r line; do
        # shellcheck disable=SC2086
        nice ./search $line >> new.txt
    done
}

nice "$py" -B check/scheme.py > new.txt
finish scheme
searches <<END
forward 2 3
forward 2 4
forward 2 5
forward 3 3
forward 3 4
forward 3 5
forward 4 4
back 2 3 9
back 2 4 12
back 2 5 15
back 3 3 13
back 3 4 18
back 3 4 19
back 3 4 20
back 3 5 22
back 4 4 24
back 4 4 25
back 4 4 26
back 3 6 27
back 3 6 28
back 3 6 29
back 5 4 30
back 5 5 37
back 5 5 38
back 5 5 39
back 5 5 40
back 5 6 45
back 5 6 46
back 5 6 47
back 6 6 54
back 6 6 56
back 7 6 63
back 7 6 64
back 7 6 65
back 7 6 66
END
finish search
searches <<END
blocks 4 4 0
blocks 4 5 0
blocks 4 7 0
blocks 6 4 0
blocks 6 5 0
blocks 6 6 0
blocks 6 8 0
blocks 8 6 0
blocks 7 4 0
blocks 7 6 0
blocks 9 4 0
blocks 9 6 0
blocks 6 6 1
blocks 6 8 1
blocks 8 6 1
blocks 8 8 1
blocks 6 10 1
blocks 10 6 1
END
cp new.txt blocks.txt
finish blocks
nice "$py" -B check/lemmas.py blocks.txt > new.txt
finish lemmas
nice "$py" -B figure/figure.py > new.txt
cmp figure/scheme.svg "$root/figure/scheme.svg"
cmp figure/scheme.tikz "$root/figure/scheme.tikz"
echo "figure: reproduced"
if [ "$mode" = long ]; then
    searches <<END
forward 3 6
back 5 6 48
back 6 8 74
back 8 8 98
END
    finish long
fi
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
