#!/usr/bin/env bash
# usage: verify.sh          about two minutes on four cores, under 1 GB of memory
#        verify.sh full     the same, then rebuilds and counts all 4138 explicit circles (see README.md for the time)
# Needs Python 3 with numpy (choose it with PYTHON=...), bash and a C++17 compiler (CXX=...). JOBS sets the number of circles built side by side.
# Works in a temporary folder and leaves no file here. Needs no network.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-default}
if [ $# -gt 1 ] || { [ "$mode" != default ] && [ "$mode" != full ]; }; then
  echo "usage: verify.sh [full]" >&2
  exit 64
fi
PY=${PYTHON:-python3}; CC=${CXX:-g++}; JOBS=${JOBS:-4}
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE= OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"$PY" -c 'import numpy' || { echo "numpy is missing, set PYTHON to a Python that has it" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
start=$SECONDS
step(){ echo; echo "== $1"; }
must_fail(){ # name, command...
  local name=$1; shift
  if "$@" > "$tmp/out" 2>&1; then echo "NOT REJECTED: $name" >&2; exit 1; fi
  grep -qE 'REJECTED|FAIL' "$tmp/out" || { echo "FAILED FOR ANOTHER REASON: $name" >&2; exit 1; }
  echo "rejected as it should be: $name ($(tail -n 1 "$tmp/out"))"
}
"$CC" -O2 -std=c++17 -o "$tmp/count" checks/count.cpp
"$CC" -O2 -std=c++17 -o "$tmp/cover" checks/explicit/cover.cpp
"$CC" -O2 -std=c++17 -o "$tmp/arc" checks/explicit/arc.cpp

step "rows of orders 17 to 39, 41 and 43"
"$PY" checks/check_rows.py
step "circle of order 243"
"$tmp/count" 243 < checks/c243.txt
step "joins and switch table"
"$PY" checks/check_joins.py
step "attachment plans"
"$PY" checks/check_plans.py
"$PY" checks/check_plans.py --no-reverses
step "exact list of open orders to 60,000, and all larger orders"
"$PY" checks/ranges.py
"$PY" checks/ranges_naive.py
"$PY" checks/tail_check.py

step "a few explicit circles, built again and counted (the smallest order of every way of building, and some others)"
mkdir "$tmp/single"
printf '%s\n' 345 2430 1500 1058 475 437 408 289 273 | SAVE="$tmp/single" xargs -P "$JOBS" -I N bash checks/explicit/explicit.sh "$tmp" "$tmp/single" order N
for n in 273 289 345 408 437 475 1058 1500 2430; do "$tmp/count" $n < "$tmp/single/$n.txt"; done
step "three complete circles by Proposition 2"
"$PY" checks/sample.py checks/plans/243.18.6.txt checks/c243.txt 1 17 17 17 17 17 27 | "$tmp/count" 4486
"$PY" checks/sample.py checks/plans/23.17.3.txt "$tmp/single/437.txt" 19 17 20 43 | "$tmp/count" 7509
"$PY" checks/sample.py checks/plans/25.17.3.txt "$tmp/single/475.txt" 19 17 17 17 | "$tmp/count" 8126

step "damaged inputs"
sed '1s/ 11 12 / 12 11 /' checks/rows.txt > "$tmp/rows.txt"
must_fail "a row with two entries exchanged" "$PY" checks/check_rows.py "$tmp/rows.txt"
sed 's/^1 3 9 /1 9 3 /' checks/c243.txt > "$tmp/c243.txt"
must_fail "the circle of order 243 with two entries exchanged" bash -c "'$tmp/count' 243 < '$tmp/c243.txt'"
sed '5s/-> 3$/-> 6/; 6s/-> 6$/-> 3/' checks/plans/37.33.3.txt > "$tmp/plan.txt"
must_fail "a plan with two images exchanged" "$PY" checks/check_plans.py "$tmp/plan.txt"
must_fail "the list without the explicit order 408" "$PY" checks/ranges.py --without 408
must_fail "the list without the explicit order 4000" "$PY" checks/ranges.py --without 4000
"$PY" checks/check_plans.py --self-test

if [ "$mode" = full ]; then
  step "all explicit circles, built again and counted"
  mkdir "$tmp/all"
  printf '%s\n' G D C H B A E F | xargs -P "$JOBS" -I P bash checks/explicit/explicit.sh "$tmp" "$tmp/all" part P
  cut -d' ' -f1 checks/logs/?.txt | sort -nu > "$tmp/want"
  cut -d' ' -f1 "$tmp"/all/?.txt | sort -nu > "$tmp/got"
  cmp "$tmp/want" "$tmp/got"
  echo "$(wc -l < "$tmp/got") circles built and counted, the same orders as in checks/logs"
else
  echo
  echo "SKIPPED: the other explicit circles of checks/logs were not built again. Use: verify.sh full"
fi
echo "ALL CHECKS PASSED (mode $mode, $((SECONDS-start)) s)"
