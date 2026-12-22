#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the referee's programs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B certify.py | diff certify.out -
nice python3 -B compare.py | diff compare.out -
echo "CERTIFICATE PASSES"
if [ "${1:-}" = "all" ]; then
  # High-precision numerics. Last digits may differ with other library versions.
  cd audit
  nice python3 -B nstar_iv.py
  nice python3 -B raw.py > raw.txt
  nice python3 -B rawcmp.py
  nice python3 -B second.py
  nice python3 -B near.py
  nice python3 -B rise.py
  nice python3 -B shape.py 0.05,0.3,0.5,0.6,0.627237841009447,0.627237841009448,0.65,1,3
  echo "ALL PROGRAMS RAN"
fi
