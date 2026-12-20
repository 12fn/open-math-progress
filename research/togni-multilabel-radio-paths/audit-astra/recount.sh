#!/usr/bin/env bash
# Recount every label-order prefix and compare it with the saved records.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR=$PWD
ulimit -v 2000000
exec 3>&1
g++ -O3 -std=c++17 -Wall -Wextra recount.cpp -o recount
compare_prefix_totals() {
    local k=$1 m=$2 width=$3
    ./recount "$k" "$m" "$width" | tee >(cat >&3) |
      diff -u <(awk -v w="$width" '$4=="max"{print $1,$2,w,$3,$6}' "v$k$m.txt") -
}
for m in {1..9}; do compare_prefix_totals 4 "$m" 7; done
for m in {1..3}; do compare_prefix_totals 6 "$m" 10; done
for m in 4 5; do compare_prefix_totals 6 "$m" 9; done
echo 'PASS all counts'
