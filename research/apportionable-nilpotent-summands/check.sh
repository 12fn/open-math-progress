#!/bin/sh
# Rerun every check in a temporary copy, one process at a time.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B verify.py | diff verify.out -
nice python3 -B brute.py | diff brute.out -
cd audit
# The referee's program prints its running time on the last line.
for seed in 1 2; do
  nice python3 -B ref_check.py $seed | sed 's/, cpu s.*//' > new.out
  sed 's/, cpu s.*//' ref_check-$seed.out | diff - new.out
done
nice python3 -B ref_extra.py | diff ref_extra.out -
echo "ALL CHECKS PASS"
