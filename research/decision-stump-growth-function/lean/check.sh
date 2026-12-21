#!/usr/bin/env bash
# Run in a fresh directory so that no module here can come from a stale build.
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_NUM_THREADS=2
build=$(mktemp -d ./.check.XXXXXX)
cleanup() {
  for f in "$build"/*; do
    if [[ -f $f ]]; then unlink "$f"; fi
  done
  rmdir "$build"
}
trap cleanup EXIT
export LEAN_PATH="$build"
for pkg in "$FC"/.lake/packages/* "$FC"; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
lean +v4.33.1 --version
for mod in OddCut Network Flow Routes Chains Saturation Orders Growth; do
  echo "Checking $mod"
  lean +v4.33.1 -j2 -o "$build/$mod.olean" "$mod.lean" | tee "$build/$mod.log"
done
for name in Stump.exact_counts Stump.theorem7 Stump.growth; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/Growth.log"
done
echo "Lean checks passed"
