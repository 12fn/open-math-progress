#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# Needs Python 3.9 or later with mpmath. "sh check.sh" takes about ten seconds.
# "sh check.sh all" adds the referee's programs (about 20 seconds in all, needs SymPy).
# PYTHON chooses the interpreter.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in example intervals bounds; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in key attack repairs; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
    echo "audit/$p.py agrees"
  done
  echo "REFEREE PROGRAMS PASS"
fi
