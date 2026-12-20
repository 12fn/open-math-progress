#!/bin/bash
# In the final theorem only, lower the strict upper decimal by one last-place unit.
set -euo pipefail
bad=$(mktemp lean/MutantXXXXXX.lean)
trap 'rm -f "$bad"' EXIT
sed '/^#print/d; s/1\.39525645615499/1.39525645615498/' lean/Optimum.lean > "$bad"
! cmp -s lean/Optimum.lean "$bad" || exit 1
if report=$(systemd-run --user --scope -q -p MemoryMax=6G lean/run.sh "$bad" 2>&1); then
  echo "Mutant accepted" >&2
  exit 1
fi
echo "$report"
grep -qi 'mismatch' <<< "$report"
grep -q 'digits' <<< "$report"
echo "OK: Lean rejected false decimal endpoint"
