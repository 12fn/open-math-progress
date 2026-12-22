#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.9 or later.
# "sh check.sh all" adds the referee's programs, which need SymPy (about a minute).
set -eu
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in pentagon check; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in exact examples large_k; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
  done
  nice "$py" -B brute.py 1 40 > new.out
  diff brute.out new.out
  echo "REFEREE PROGRAMS PASS"
fi
