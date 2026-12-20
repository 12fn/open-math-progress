#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
NINE_BUILD=$(mktemp -d "$PWD/lean/build.XXXXXX")
export NINE_BUILD
trap 'rm "$NINE_BUILD"/* && rmdir "$NINE_BUILD"' EXIT
./lean/run --version
for file in Reduction Affine Pencil Moments Local Invariant Sparse Mixed Frame Exclusion Field Witness Distance Codes Exact; do
  echo "Checking $file"
  ./lean/run -o "$NINE_BUILD/$file.olean" "lean/$file.lean" | tee "$NINE_BUILD/$file.log"
  if grep 'depends on axioms' "$NINE_BUILD/$file.log" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
      echo 'Unexpected dependencies' >&2
      exit 1
  fi
done
grep -qF "'Nine.exact_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]" "$NINE_BUILD/Exact.log"
python3 lean/mutation.py "$NINE_BUILD"
