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
nice python3 -B witnesses.py | diff witnesses.out -
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  # Contains some floating-point output, so it is shown and not compared.
  cd audit
  nice python3 -B core_test.py 400
  nice python3 -B big_test.py
  nice python3 -B symbolic.py
  echo "ALL PROGRAMS RAN"
fi
