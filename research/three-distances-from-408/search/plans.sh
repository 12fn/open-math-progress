#!/usr/bin/env bash
# usage: plans.sh OUT [f a e]      searches for all 51 plans, or for one, and writes them to the folder OUT
# The proof does not use this program. It uses the files in ../checks/plans, which check_plans.py tests.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$1; mkdir -p "$out"; export CHECKS="$here/../checks"
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT; "${CXX:-g++}" -O2 -std=c++17 -o "$tmp/plan" "$here/plan.cpp"
one(){ local o="$out/$1.$2.$3.txt"; [ -s "$o" ] || if [ "$1" = 243 ]; then "$tmp/plan" "$1" "$2" "$3" 6 5000 8 5 > "$o"; else "$tmp/plan" "$1" "$2" "$3" 60 > "$o"; fi; }
if [ $# = 4 ]; then one "$2" "$3" "$4"; exit 0; fi
for f in 19 23 25 27 31 37; do one $f 17 1; for a in 17 19 21 23 25 27 29 31 33; do if [ $((a+3)) -le $((f+1)) ]; then one $f $a 3; fi; done; done
for a in $(seq 17 30); do one 243 $a $((38-a)); done; one 243 31 5; one 243 18 6
