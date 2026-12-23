#!/usr/bin/env bash
# bash verify.sh        quick mode: Python 3 and a C++ compiler, one process at a time
# bash verify.sh full   also the check in exact fractions (needs gmpy2) and the Lean build (needs FC, see lean/run.sh)
# JOBS sets how many processes run side by side in full mode (default 3). No network. Everything is built in a temporary folder.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-quick}
case $mode in quick|full) ;; *) echo "usage: bash verify.sh [full]"; exit 2;; esac
PY=${PYTHON:-python3}
CXX=${CXX:-g++}
export JOBS=${JOBS:-3} PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
skipped=0
# Large runs get a limit of 4 GB where systemd can set one.
if systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 true 2>/dev/null; then
  heavy() { systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 "$@"; }
else
  heavy() { "$@"; }
fi
# must_fail TEXT command...: the command has to end with exit code 1 and print TEXT
must_fail() {
  local text=$1 code=0
  shift
  "$@" > "$tmp/planted.txt" 2>&1 || code=$?
  if [ "$code" -ne 1 ] || ! grep -q -- "$text" "$tmp/planted.txt"; then
    echo "PLANTED ERROR WAS NOT REJECTED: $*"
    exit 1
  fi
  echo "rejected: ${*##*/}"
}

echo "== The numbers in the examples"
"$PY" checks/examples.py
echo "== The counting steps of the proof, exact"
"$PY" checks/check_steps.py 6 15
echo "== Special kinds of distances, exact"
"$PY" checks/check_star.py
"$PY" checks/check_resistance.py

echo "== The inequality in six variables, target 5.06, interval arithmetic"
"$CXX" -O2 -frounding-math -ffp-contract=off -o "$tmp/interval_check" checks/interval_check.cpp
heavy "$tmp/interval_check" 83 200 23 40 253 50
echo "== The same inequality in whole numbers"
"$CXX" -O2 -o "$tmp/second_check" checks/second_check.cpp
heavy "$tmp/second_check" 253 50

echo "== Planted errors"
must_fail "stuck" "$tmp/interval_check" 83 200 0 1 253 50     # weights without the correction, lambda = 0
must_fail "stuck" "$tmp/interval_check" 83 200 23 40 9 2      # target 4.5, which is false
must_fail "NOT COVERED" "$tmp/second_check" 5 1               # target 5.00, which is false
if "$PY" -c 'import gmpy2' 2>/dev/null; then
  have_gmpy2=1
  printf '\006' > "$tmp/one_leaf"                             # one box, no cuts: the bound cannot hold
  check_split_one_leaf() { "$PY" checks/check_split.py 415 575 5060 0 < "$tmp/one_leaf"; }
  must_fail "bound too large" check_split_one_leaf
else
  have_gmpy2=0
fi

echo "== The referee's own tests"
( cd audit-opus/programs
  "$PY" steps.py 1 300
  "$PY" starpot.py 1 )                                       # runs classes.py too

if [ "$mode" = quick ]; then
  echo "Not run in quick mode: the check in exact fractions and the Lean build (bash verify.sh full)."
else
  echo "== The inequality in exact fractions, eight parts, $JOBS at a time"
  if [ "$have_gmpy2" = 1 ]; then
    "$CXX" -O2 -o "$tmp/propose_split" checks/propose_split.cpp
    cat > "$tmp/part.sh" <<'IN'
set -euo pipefail
"$1/propose_split" 415 575 5060 2000000000 "$3" 2> "$1/propose$3.txt" | "$2" checks/check_split.py 415 575 5060 "$3" > "$1/part$3.txt"
IN
    # the largest parts come first
    heavy bash -c 'printf "%s\n" 6 5 4 3 2 1 0 7 | xargs -P "$JOBS" -I{} bash "$0/part.sh" "$0" "$1" {}' "$tmp" "$PY"
    cat "$tmp"/part[0-7].txt
    n=$(cat "$tmp"/part[0-7].txt | grep -c "^EXACT CHECK PASSED")
    [ "$n" -eq 8 ] || { echo "only $n of 8 parts passed"; exit 1; }
  else
    echo "SKIPPED: the check in exact fractions needs the Python package gmpy2."
    skipped=1
  fi
  echo "== Lean"
  if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern|unsafe)\b' lean/*.lean lean/Cert2/*.lean; then
    echo "forbidden word in a Lean file"
    exit 1
  fi
  code=0
  heavy bash lean/run.sh > "$tmp/lean.txt" 2>&1 || code=$?
  cat "$tmp/lean.txt"
  if [ "$code" -eq 3 ]; then
    echo "SKIPPED: the Lean build needs Lean and a built Mathlib, see lean/run.sh."
    skipped=1
  elif [ "$code" -ne 0 ]; then
    echo "LEAN BUILD FAILED"
    exit 1
  else
    "$PY" - "$tmp/lean.txt" <<'IN'
import re, sys
found = {n: a.split(', ') for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", open(sys.argv[1]).read())}
P = 'InversionBound.'
want = {P + n for n in ('metricFootrule', 'metricImproved', 'metricRefined', 'metricThirteenFifths',
                        'Table.matrixBound', 'Table.ultraBound', 'Table.weightedUltraBound')}
assert set(found) == want, set(found) ^ want
assert all(sorted(a) == ['Classical.choice', 'Quot.sound', 'propext'] for a in found.values())
print('axioms of all seven theorems: propext, Classical.choice, Quot.sound')
IN
  fi
fi
if [ "$skipped" = 1 ]; then
  echo "ALL CHECKS THAT WERE RUN PASSED. Some were skipped, see above."
else
  echo "ALL CHECKS PASSED"
fi
