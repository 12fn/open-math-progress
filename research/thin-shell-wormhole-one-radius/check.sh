#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh" needs only Python 3. "sh check.sh all" adds the referee's
# programs, which need SymPy and mpmath (under a minute).
set -eu
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in exact numerical; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in derive family dynamics; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
  done
  echo "REFEREE PROGRAMS PASS"
fi
