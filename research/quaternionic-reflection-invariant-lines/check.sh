#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds three of the referee's programs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B check.py | diff check.out -
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  nice python3 -B groups.py | diff groups.out -
  nice python3 -B shift_and_s16.py | diff shift_and_s16.out -
  nice python3 -B targeted.py | diff targeted.out -
  echo "ALL CHECKS PASS"
fi
