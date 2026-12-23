#!/usr/bin/env bash
# Runs the checks from this folder, without network. It names every part that it skips.
# usage: bash verify.sh [full]        "full" adds the search over all 2^20 bans at n = 4 (about 12 minutes)
# needs: Python 3. Optional: g++, a CaDiCaL 2.x that writes LRAT proofs (variable CADICAL),
#        Lean with a built Mathlib project (variable FC, default ~/lean/formal-conjectures).
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
PY="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
skipped=()

echo "== Python checks"
cd "$here/checks"
"$PY" check_certs.py
"$PY" cover4.py
"$PY" other_readings.py
"$PY" small_bans.py

echo "== Exhaustive searches (g++)"
if command -v g++ > /dev/null; then
  g++ -O2 -std=c++17 -o "$tmp/exhaust" exhaust.cpp
  for b in "" "012" "012 021" "01"; do "$tmp/exhaust" 3 $b | tee -a "$tmp/n3"; done
  test "$(grep -c 'best falls 0, worst falls 0' "$tmp/n3")" = 4
  "$tmp/exhaust" 4 01 | tee "$tmp/n4"
  grep -q 'core sizes 1:65336 2:200 .*best falls 0, worst falls 1800, falls with unique cores 0' "$tmp/n4"
  if [ "${1:-}" = full ]; then
    g++ -O2 -std=c++17 -o "$tmp/exhaust_all" exhaust_all.cpp
    "$tmp/exhaust_all" | tee "$tmp/all"
    grep -q 'classes 44832 .*strong RI holds 245 .*the two agree in 44832' "$tmp/all"
  else
    skipped+=("all 2^20 bans at n = 4 (run: bash verify.sh full)")
  fi
else
  skipped+=("exhaustive searches at n = 3 and 4: no g++")
fi

echo "== Rules and SAT refutations (CaDiCaL)"
cad="$(command -v "${CADICAL:-cadical}" || true)"
if [ -n "$cad" ]; then
  "$PY" check_rules.py "$cad"
  for n in 4 5 6; do "$PY" check_usable.py $n "$cad"; done
  "$PY" mutation.py "$cad"
else
  skipped+=("rules X, T, M, the refutations at n = 4, 5, 6 and the mutation test: no cadical, set CADICAL")
fi

echo "== Lean"
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lake > /dev/null; then
  skipped+=("Lean: lake is not on the path")
elif [ ! -e "$FC/lean-toolchain" ]; then
  skipped+=("Lean: no Mathlib project found, set FC")
else
  bash "$here/lean/check.sh"
fi

echo
if [ ${#skipped[@]} -eq 0 ]; then
  echo "ALL CHECKS PASSED"
else
  echo "THE CHECKS THAT RAN PASSED. SKIPPED:"
  printf '  - %s\n' "${skipped[@]}"
fi
