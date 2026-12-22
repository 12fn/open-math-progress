#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.9 or later (a few seconds).
# "sh check.sh all" adds the programs of the referee and the auditor; the two
# of the referee need the package networkx.
# PYTHON chooses the interpreter.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in example check; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in three_partition sites_check sites_c3; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
    echo "audit/$p.py agrees"
  done
  echo "REFEREE AND AUDIT PROGRAMS PASS"
fi
