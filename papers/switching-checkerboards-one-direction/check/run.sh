#!/bin/sh
# Runs all checks and compares the output and the figures with the stored files. Writes nothing in this folder.
# About half a minute, one process at a time, at most 250 MB. Needs Python 3.9 or later (standard library only) and a
# C++ compiler. No network. The variables PYTHON and CXX select the programs.
set -u
py=${PYTHON:-python3}
cxx=${CXX:-g++}
dir=
fail() { echo "CHECKS FAILED: $1"; clean; exit 1; }
clean() { [ -z "$dir" ] || { rm -f "$dir/exhaustive"; rmdir "$dir"; }; dir=; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
[ -f "$root/check/logs/check.log" ] && [ -f "$root/check/logs/exhaustive.log" ] || fail "a file in check/logs is missing"
dir=$(mktemp -d) || fail "no temporary folder"
"$cxx" -O2 -std=c++17 -o "$dir/exhaustive" "$root/check/exhaustive.cpp" || fail "exhaustive.cpp does not compile"

# 1. small sizes, all matrices; 4 x 4 and 4 x 5 in two ways
all=$(for size in "4 4 search" "4 4 table" "4 5 search" "4 5 table" "4 6 table" "5 5 table"; do
    nice "$dir/exhaustive" $size || echo "exhaustive.cpp stopped with an error"
done)
echo "$all"
echo "$all" | diff "$root/check/logs/exhaustive.log" - || fail "the output differs from check/logs/exhaustive.log"
for size in "4 4" "4 5"; do
    [ "$("$dir/exhaustive" $size search | sed s/search/table/)" = "$("$dir/exhaustive" $size table)" ] || fail "the two ways differ"
done
for plant in 1 2; do            # planted errors: pits are ignored; some switches are forgotten
    "$dir/exhaustive" 4 4 table $plant | grep -q "some start fails for 0 of them" && fail "planted error $plant was not noticed"
done
echo "exhaustive: 2 planted errors noticed"
clean

# 2. the steps of the proof, the counterexample, the printed matrices
new=$(nice "$py" -I -B "$root/check/check.py") || { echo "$new"; fail "check.py found an error"; }
echo "$new"
echo "$new" | diff "$root/check/logs/check.log" - || fail "the output differs from check/logs/check.log"
echo "$new" | grep -q "^ALL TESTS PASS$" || fail "a test failed"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
