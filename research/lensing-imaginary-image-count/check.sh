#!/bin/sh
# Rerun the contour checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the referee's faster programs.
# Floating-point output may differ in the last digits on other machines,
# so it is shown and not compared. Every program stops if a check fails.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B contours.py
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in shi_values constants quadrature conflict thresholds; do
    echo "== $p"
    nice python3 -B $p.py
  done
  # Slower: named_lenses.py, gaps.py, asymptotic.py, random_lenses.py
fi
echo "PROGRAMS FINISHED"
