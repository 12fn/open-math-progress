#!/bin/bash
# Runs the checks described in README.md. No network. Says what it skips. About two minutes.
# PYTHON and CXX choose another Python or C++ compiler.
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}; CXX=${CXX:-g++}; export PYTHONDONTWRITEBYTECODE=1
skipped=()
have() { "$PY" -c "import $1" >/dev/null 2>&1; }
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT

echo "== 1. The worked example (standard library)"
"$PY" checks/worked_example.py

echo "== 2. The five certified examples, ball arithmetic"
if have flint && have numpy && have scipy; then
  "$PY" checks/test_second_check.py
elif have flint; then
  for k in E1 E2 E3 R1 R2; do
    "$PY" checks/second_check.py $k | tee "$tmp/out"; grep -q "^$k CERTIFIED" "$tmp/out"
  done
  skipped+=("altered problems and altered programs for second_check.py (numpy or scipy missing)")
else
  skipped+=("second_check.py and its tests (python-flint missing)")
fi

echo "== 3. The same examples, two interval programs in C++"
if command -v "$CXX" >/dev/null 2>&1; then
  "$CXX" -std=c++17 -O2 -ffp-contract=off -o "$tmp/tm" audit-opus/tm_check.cpp
  "$CXX" -std=c++17 -O2 -ffp-contract=off -DNW=16 -o "$tmp/edge" checks/edge_enclosure.cpp
  must_pass()   { local n=$1; shift; if "$@" >"$tmp/out"; then echo "certified: $n | $(tail -1 "$tmp/out")"; else cat "$tmp/out"; echo "FAILED: $n"; exit 1; fi; }
  must_refuse() { local n=$1; shift; if "$@" >"$tmp/out"; then cat "$tmp/out"; echo "NOT REFUSED: $n"; exit 1; else local rc=$?; if [ $rc -gt 100 ]; then echo "CRASHED: $n"; exit 1; fi; echo "refused as it should be: $n"; fi; }
  # tm: r1 r2 g1 g2 a1 a2 (units 1e-6), start n1 n2 / denominator, T, D1 D2 (1e-3), weights, bound (1e-7)
  must_pass "E1, tm_check" "$tmp/tm" 346000 32000 10 30 3900000 36000 3 1 4 51 1230 1350 1 1 8760000
  must_pass "E2, tm_check" "$tmp/tm" 140000 345000 50 11000 270000 990000 1100 5 1105 31 1287 1409 0 1 28600
  must_pass "E3, tm_check" "$tmp/tm" 1000000 80000 10 30 3900000 66000 3 1 4 20 1347 1352 1 1 9000000
  must_pass "R1, tm_check" "$tmp/tm" 150000 340000 400 12000 300000 990000 30 1 31 31 1274 1417 0 1 217500
  must_pass "R2, tm_check" "$tmp/tm" 770000 58000 10 17 4500000 30000 17 10 27 31 1223 1154 1 1 8990000
  must_refuse "E2 with a bound above the true edge minimum" "$tmp/tm" 140000 345000 50 11000 270000 990000 1100 5 1105 31 1287 1409 0 1 28731
  must_refuse "E2 with a bound below the value at the point" "$tmp/tm" 140000 345000 50 11000 270000 990000 1100 5 1105 31 1287 1409 0 1 28400
  must_refuse "E2 with the weights of the types exchanged" "$tmp/tm" 140000 345000 50 11000 270000 990000 1100 5 1105 31 1287 1409 1 0 28600
  must_refuse "E1 with both amounts 1.5, on the edge" "$tmp/tm" 346000 32000 10 30 3900000 36000 3 1 4 51 1500 1500 1 1 8760000
  must_refuse "E1 with a bound above the true minimum on the edge sum=3" "$tmp/tm" 346000 32000 10 30 3900000 36000 3 1 4 51 1230 1350 1 1 8787000
  same_value()  { local v=$1; shift; "$@" >"$tmp/out" || true; grep -qF "point e in [$v" "$tmp/out" || { cat "$tmp/out"; echo "WRONG VALUE, expected $v"; exit 1; }; echo "same value as second_check.py: $v"; }
  same_value 0.87499844 "$tmp/tm" 346000 32000 10 30 3900000 36000 3 1 4 51 1230 1350 1 1 8760000
  same_value 0.002841992 "$tmp/tm" 140000 345000 50 11000 270000 990000 1100 5 1105 31 1287 1409 0 1 28600
  must_pass "E2, edge_enclosure" "$tmp/edge" 14000 34500 5 1100 27000 99000 9000 33000 1100 1105 5 31 1287 1409 0 1 28600
  must_pass "R1, edge_enclosure" "$tmp/edge" 15000 34000 40 1200 30000 99000 10000 33000 30 31 1 31 1274 1417 0 1 217500
  must_refuse "E2 with a wrong ratio, edge_enclosure" "$tmp/edge" 14000 34500 5 1100 27000 99000 18000 66000 1100 1105 5 31 1287 1409 0 1 28600
else
  skipped+=("tm_check.cpp and edge_enclosure.cpp (no C++ compiler)")
fi

echo "== 4. Floating-point tests of the theorems (not proofs)"
if have numpy && have scipy; then
  "$PY" checks/check_criterion.py | tee "$tmp/out"
  grep -q "^A: cases 400 violations 0 " "$tmp/out"; grep -q "did not win 0$" "$tmp/out"
  grep -q "^C: cases 200 violations 0 " "$tmp/out"; grep -q "closed forms 0$" "$tmp/out"
  "$PY" checks/one_variable.py
else
  skipped+=("check_criterion.py and one_variable.py (numpy or scipy missing)")
fi

echo
if [ ${#skipped[@]} -eq 0 ]; then echo "ALL CHECKS PASSED, nothing skipped"
else echo "CHECKS THAT RAN PASSED. SKIPPED:"; printf '  - %s\n' "${skipped[@]}"; fi
