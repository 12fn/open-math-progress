#!/bin/sh
# Rerun the check in a temporary copy.
# "sh check.sh all" adds the referee's program (NumPy, SymPy). Its rounding
# errors differ between machines, so its output is shown and not compared.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -B check.py > new.out
diff check.out new.out
echo "MAIN CHECK PASSES"
if [ "${1:-}" = "all" ]; then
  nice "$py" -B audit/pinv.py
  echo "REFEREE PROGRAM FINISHED"
fi
