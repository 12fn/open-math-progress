#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the referee's programs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B check.py | diff check.out -
nice python3 -B distribution.py | diff distribution.out -
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  nice python3 -B small.py 8 | diff small.out -
  nice python3 -B fam.py | diff fam.out -
  nice python3 -B big.py | diff big.out -
  nice python3 -B thesis_check.py | diff thesis_check.out -
  echo "ALL CHECKS PASS"
fi
