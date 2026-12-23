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

echo "== Trees counted from the definition"
"$PY" -B checks/count.py
echo "== Exact shares, the bound, and the numbers on the page"
"$PY" -B checks/shares.py
echo "== Altered statement: the bound 0.606"
must_fail "R_2(103) = 0.606001 is not below 0.606000" "$PY" -B checks/shares.py --altered
echo "== The integral of Step 2 and the growth bound of Step 3"
"$PY" -B checks/integral.py
echo "ALL CHECKS PASSED"
