#!/bin/bash
set -euo pipefail
: "${FC:?Set FC to the formal-conjectures checkout}"
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH=lean
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$d"
done
lean --version
if [ "$#" = 0 ]; then
  python3 -B lean/data.py | cmp - lean/Data.lean
  set -- Protocol Data Verify Basis Physical Obstruction Direction Patterns Mutations
fi
for module in "$@"; do
  lean -j 2 -o "lean/$module.olean" "lean/$module.lean"
done
