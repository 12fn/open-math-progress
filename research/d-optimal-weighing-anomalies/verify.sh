#!/usr/bin/env bash
# Runs every check from this folder. No network. Needs Python 3.10+ and g++. Lean is optional.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
"$PY" -c 'import sys; sys.exit(sys.version_info < (3,10))' || { echo "Python 3.10 or newer is needed." >&2; exit 1; }
for name in check_witnesses check_small check_single explicit_1279 more_orders; do
  echo "== checks/$name.py"
  "$PY" -B "checks/$name.py"
done
echo "== six-optima/verify.sh"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash six-optima/verify.sh "$@" 2>&1 | tee "$log"
if grep -q "LEAN CHECKS PASSED" "$log"; then
  echo "ALL CHECKS PASSED"
else
  echo "ALL OTHER CHECKS PASSED. The Lean files were skipped, see above."
fi
