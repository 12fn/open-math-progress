#!/usr/bin/env bash
# Runs the checks, see README.md.   usage: bash verify.sh
# Needs Python 3 and its standard library.  No network.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=          # the checks rely on assert
PY="${PYTHON:-python3}"
if [ "$#" -gt 0 ]; then
  echo "unknown argument.  usage: bash verify.sh" >&2
  exit 64
fi

must_fail(){                    # must_fail TEXT command...: exit code 1 and TEXT in the output, or we stop
  local text="$1" out code=0; shift
  out=$("$@" 2>&1) || code=$?
  printf '%s\n' "$out" | tail -n 1
  if [ "$code" -ne 1 ] || ! printf '%s\n' "$out" | grep -qF -- "$text"; then
    printf '%s\n' "$out" >&2
    echo "ERROR: an altered statement was not rejected as expected (exit code $code)." >&2
    exit 1
  fi
  echo "   rejected, as it should be"
}

echo "== Example, Rosen's condition, potential, indefinite case (exact)"
"$PY" -B checks/exact.py
echo "== Altered statement: Rosen's condition always holds"
must_fail "FAIL: Rosen's condition" "$PY" -B checks/exact.py --altered rosen
echo "== Altered statement: Phi is convex on the whole gain box"
must_fail "FAIL: Phi is not convex" "$PY" -B checks/exact.py --altered convex
echo "== Random games (floating point, illustration)"
"$PY" -B checks/random_games.py
echo "ALL CHECKS PASSED"
