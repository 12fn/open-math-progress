#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
# The certified ratio data live in the neighbouring public folder. Nothing is written there.
data=../archimedean-lattice-orientation-bounds
if [[ ! -f "$data/ratios.py" ]]; then
  echo "Missing folder $data: keep both folders side by side, as in the repository" >&2
  exit 1
fi
if [[ -n "${PYTHONOPTIMIZE:-}" ]]; then
  echo 'Python assertions must be enabled' >&2
  exit 1
fi
(cd "$data" && bash "$here/scope.sh" python3 -B ratios.py)
bash scope.sh python3 -B squares.py
bash scope.sh python3 -B check_identity.py
lean_result=$(bash scope.sh bash lean.sh Packing.lean)
printf '%s\n' "$lean_result"
test "$lean_result" = "'Packing.packing_gap' depends on axioms: [propext, Classical.choice, Quot.sound]"
echo 'All checks passed.'
