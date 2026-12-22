#!/bin/bash
# Usage: bash verify.sh           checker and mutation test (Python standard library only)
#        bash verify.sh referee   also the referee's programs (python-flint, NumPy, SciPy, mpmath)
# Set PYTHON to choose another interpreter.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=${PYTHON:-python3}
result=$("$py" -I -S -B check.py cert.json)
printf '%s\n' "$result"
grep -q '^PASS' <<<"$result"
"$py" -I -S -B mutation.py
if [[ "${1:-}" == referee ]]; then
  scratch=$(mktemp -d)
  trap 'rm -rf -- "$scratch"' EXIT
  cd audit-opus
  "$py" at312.py
  "$py" events.py
  "$py" fuzz.py | tee "$scratch/fuzz"
  test "$(grep -c 'failures 0$' "$scratch/fuzz")" = 2
  for part in S- S+ A+ A-; do "$py" paths.py "$part" | tee "$scratch/path"; grep -q "^$part OK" "$scratch/path"; done
  "$py" branches.py
  "$py" more_mutations.py "$scratch" | tee "$scratch/more"
  test "$(grep -c '^ok ' "$scratch/more")" = 21
  if grep -q '^BAD' "$scratch/more"; then exit 1; fi
  echo 'All programs ran without a failure. Compare the numbers with the .log files in audit-opus.'
else
  echo 'All checks passed.'
fi
