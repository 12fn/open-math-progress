#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the referee's programs (mpmath, NumPy, SymPy).
set -eu
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in certificate five brute; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in sym grid tangent extra; do
    # grid.py prints its running time at the end of its first line
    nice "$py" -B $p.py | sed 's/ secs .*//' > new.out
    sed 's/ secs .*//' $p.out | diff - new.out
  done
fi
echo "ALL CHECKS PASS"
