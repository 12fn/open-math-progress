#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# Needs python-flint 0.9.0. "sh check.sh all" adds the referee's programs, which
# need mpmath, SymPy, NumPy and SciPy. Their floating-point output may differ in
# the last digits on other machines, so it is shown and not compared.
set -eu
py=${PYTHON:-python3}
pys=${PYTHON_SCIPY:-$py}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -B certify.py > new.out
diff certify.out new.out
nice "$py" -B certify.py 208 > new.out
diff certify-208.out new.out
nice "$py" -B brute.py > new.out
diff brute.out new.out
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in symb counter tiny own; do
    echo "== $p"
    nice "$py" -B $p.py
  done
  for p in thr scan scan2 sampling dots shear; do
    echo "== $p"
    nice "$pys" -B $p.py
  done
  echo "REFEREE PROGRAMS FINISHED"
fi
