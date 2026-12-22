#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.8 or later.
# "sh check.sh all" adds the referee's programs (NumPy, SciPy and networkx, about two minutes).
# "sh check.sh solids" also rebuilds the solids from scratch (about five minutes).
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
echo "MAIN CHECKS PASS"
case "${1:-}" in all|solids)
  cd audit
  if [ "$1" = solids ]; then
    nice "$py" -B solids.py > new.out
    diff solids.out new.out
  fi
  for p in audit colour swap_cube; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
  done
  echo "REFEREE PROGRAMS PASS";;
esac
