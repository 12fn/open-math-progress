#!/usr/bin/env bash
# bash verify.sh        short checks, under a minute, Python 3 only
# bash verify.sh full   everything, about eight minutes, up to 3 GB; last step needs g++
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=
PY="${PYTHON:-python3}"

if [ "$#" -gt 1 ]; then
  echo "usage: bash verify.sh [full]" >&2
  exit 64
fi
mode="${1-default}"
case "$mode" in
  default | full) ;;
  *) echo "usage: bash verify.sh [full]" >&2; exit 64 ;;
esac

run() {
  echo "== $*"
  "$PY" -B "$@"
}

# An altered claim must be rejected with exit code 3 and a line "REJECTED".
must_reject() {
  echo "== $* (must be rejected)"
  local out code=0
  out=$("$PY" -B "$@" 2>&1) || code=$?
  echo "$out"
  if [ "$code" -ne 3 ] || ! grep -q '^REJECTED' <<< "$out"; then
    echo "FAILED: the altered claim was not rejected as expected (exit code $code)" >&2
    exit 1
  fi
}

run checks/worked_example.py
must_reject checks/worked_example.py altered
run checks/values.py
must_reject checks/values.py altered
run checks/counterexamples_relations.py
run checks/counterexamples_ranks.py
run checks/inequalities.py
run audit-opus/programs/conf.py
run audit-opus/programs/lem.py
run audit-opus/programs/mat.py

if [ "$mode" = default ]; then
  run checks/small_matroids.py 7
  run checks/all_minimisers.py 12
  echo "SKIPPED: matroids with 8 points, optimal sets with 13 and 14 points, the referee's search. Use: bash verify.sh full"
  echo "ALL SHORT CHECKS PASSED"
  exit 0
fi

run checks/small_matroids.py 8
run checks/all_minimisers.py 14
if ! command -v g++ > /dev/null; then
  echo "SKIPPED: the referee's search, because g++ was not found."
  echo "ALL OTHER CHECKS PASSED"
  exit 0
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "== referee's search, 86 pairs of rank and size"
g++ -O2 -std=c++17 -o "$tmp/enum2" audit-opus/programs/enum2.cpp
"$tmp/enum2" 2 17 18 18 19 19 20 19 15 > "$tmp/out.txt"
if grep -q 'DIFFERENT' "$tmp/out.txt"; then
  grep 'DIFFERENT' "$tmp/out.txt" >&2
  exit 1
fi
pairs=$(grep -c '^n=.* OK' "$tmp/out.txt")
if [ "$pairs" -ne 86 ]; then
  echo "FAILED: expected 86 pairs, found $pairs" >&2
  exit 1
fi
echo "86 pairs agree with the formula"
echo "ALL CHECKS PASSED"
