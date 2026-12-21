#!/usr/bin/env bash
set -euo pipefail
ulimit -f 4480
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.33.1
build=$(mktemp -d ./lean/build.XXXXXXXX)
cleanup_build() {
  for obj in "$build"/*.olean "$build"/report; do
    if test -f "$obj"; then unlink "$obj"; fi
  done
  rmdir "$build"
}
trap cleanup_build EXIT
export LEAN_PATH="$build"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$lib"
done
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean; then
  echo "Unexpected declaration or tactic" >&2
  exit 1
fi
for unit in Axis Line Weights Cubic Rolle Escape Neighborhood Implicit Force Branch Uniform Sharpness All; do
  printf 'Checking %s\n' "$unit"
  lean -j 3 -R lean -o "$build/$unit.olean" "lean/$unit.lean" 2>&1 | tee -a "$build/report"
done
if grep -E 'warning:|error:|sorryAx' "$build/report"; then exit 1; fi
for name in axis_count special_unique line_count sharp_and_singular schur_positive Q_deriv \
    cubic graph_bound localization real_plane neighborhood implicit_graph simple_graph branch \
    make_chart uniform_bound open_sharpness arbitrary_line; do
  grep -Fxq "'Sharp.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/report"
done
echo 'All Lean checks passed.'
