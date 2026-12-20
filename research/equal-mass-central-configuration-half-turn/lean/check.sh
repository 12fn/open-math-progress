#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR=$PWD
export LOCAL_LEAN
LOCAL_LEAN=$(mktemp -d ./build-XXXXXXXX)
cleanup_build() {
  for f in "$LOCAL_LEAN"/*.olean; do
    if test -f "$f"; then unlink "$f"; fi
  done
  rmdir "$LOCAL_LEAN"
}
trap cleanup_build EXIT
./run --version
python3 generate.py --check
for m in Model Bounds Data Lift Scalar Edge Linear Fixed Physics Geometry; do
  echo "Checking $m"
  ./run -o "$LOCAL_LEAN/$m.olean" "$m.lean"
done
output=$(./run Main.lean) || { echo "$output"; exit 1; }
echo "$output"
grep -Fxq "'Half.located' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$output"
grep -Fxq "'Half.fourteen' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$output"
python3 mutate.py
