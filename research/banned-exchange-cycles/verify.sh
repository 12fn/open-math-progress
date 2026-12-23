#!/usr/bin/env bash
# Runs the checks from this folder, without network. It names every part that it skips.
# usage: bash verify.sh [full]        "full" adds the search over all 2^20 bans at n = 4 (about 12 minutes),
#                                   the proof for n = 7 (about 3 minutes, 2 GB of memory, 1 GB of temporary disk space)
#                                   and the tree of Theorem 33 for length 6 (about 14 minutes with 4 processes)
# needs: Python 3. Optional: g++, the Python package python-sat, a CaDiCaL 2.x that writes LRAT proofs (variable CADICAL),
#        Lean with a built Mathlib project (variable FC, default ~/lean/formal-conjectures).
set -euo pipefail
if [ $# -gt 1 ] || { [ $# -eq 1 ] && [ "$1" != full ]; }; then
  echo "usage: bash verify.sh [full]" >&2; exit 2
fi
cd "$(dirname "$0")"
here="$PWD"
PY="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONOPTIMIZE=          # the checks use assert
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
skipped=()

echo "== Python checks"
cd "$here/checks"
"$PY" check_certs.py
"$PY" cover4.py
"$PY" other_readings.py
"$PY" small_bans.py

echo "== Every number of agents: Theorem 5 and rule SC"
cd "$here/checks-every-n"
"$PY" check_tree4.py
if "$PY" check_tree4.py tree4_altered.json > "$tmp/altered" 2>&1; then
  echo "FAILED: the altered tree was accepted"; exit 1
fi
grep -q '^AssertionError: (\[' "$tmp/altered"      # rejected for the right reason, not because a file is missing
echo "the altered tree is rejected"
"$PY" mutate.py
for n in 4 5 6; do "$PY" check_sc.py $n | tee "$tmp/sc"; grep -q 'fails in all of them' "$tmp/sc"; done

echo "== Every number of agents: Theorem 33"
"$PY" check_tree6.py c4.json
"$PY" check_tree6.py c5.json
"$PY" mutate6.py c5.json "$tmp/c5_damaged.json"
rc=0; "$PY" check_tree6.py "$tmp/c5_damaged.json" > "$tmp/c5_out" 2>&1 || rc=$?
test "$rc" -eq 3      # 3 means: rejected by the checker itself. A crash or a missing file gives another code.
grep '^REJECTED: the listed rule clauses do not refute type' "$tmp/c5_out"
echo "the damaged tree for length 5 is rejected"
"$PY" mutate6.py c4.json
if [ "${1:-}" = full ]; then
  "$PY" check_tree6.py c6-1.jsonl.xz c6-2.jsonl.xz
else
  skipped+=("the tree of Theorem 33 for length 6 (run: bash verify.sh full)")
fi

echo "== Every number of agents: small cases with python-sat"
if "$PY" -c 'import pysat' 2> /dev/null; then
  for c in check_full3 check_squares; do
    "$PY" $c.py | tee "$tmp/small"
    test "$(tail -n 1 "$tmp/small")" = "(3, 2) 0"      # no family is left
  done
  "$PY" test_prop10.py 1 20 4 | tee "$tmp/p10"
  grep -q ' bad 0$' "$tmp/p10"
else
  skipped+=("small cases of Lemmas 15 and 19 and random tests of Proposition 10: no python-sat")
fi

cd "$here/checks"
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
  echo "== Two families with seven agents"
  "$PY" "$here/checks-every-n/families7.py" "$cad"
else
  skipped+=("rules X, T, M, the refutations at n = 4, 5, 6 and the mutation test: no cadical, set CADICAL")
  skipped+=("the two families with seven agents (C2, C11, C12): no cadical, set CADICAL")
fi

echo "== Conjecture 1 for seven agents"
if [ "${1:-}" != full ]; then
  skipped+=("Conjecture 1 for n = 7 (run: bash verify.sh full)")
elif [ -z "$cad" ]; then
  skipped+=("Conjecture 1 for n = 7: no cadical, set CADICAL")
elif ! command -v g++ > /dev/null; then
  skipped+=("Conjecture 1 for n = 7: no g++")
else
  "$PY" "$here/checks-every-n/make7.py" "$tmp/clauses7.txt"
  cmp "$tmp/clauses7.txt" "$here/checks-every-n/clauses7.txt"
  "$PY" "$here/checks-every-n/check7.py" "$cad" "$tmp"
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
