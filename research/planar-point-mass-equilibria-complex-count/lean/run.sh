#!/usr/bin/env bash
# Start in the project root, within the resource scope set by verify.sh.
set -euo pipefail
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.33.1
build=$(mktemp -d ./lean/objects.XXXXXXXX)
trap 'rm -f "$build/Local.olean" "$build/report"; rmdir "$build"' EXIT
export LEAN_PATH="$build"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$lib"
done
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean; then
  echo "Unexpected declaration or tactic" >&2
  exit 1
fi
test_unit() {
  lean -j 3 -R lean "$@" >> "$build/report" 2>&1 || {
    cat "$build/report"
    exit 1
  }
}
test_unit -o "$build/Local.olean" lean/Local.lean
for unit in Charts Cover Degree; do
  test_unit "lean/$unit.lean"
done

cat "$build/report"
if grep -E 'warning:|error:' "$build/report"; then exit 1; fi
for name in crossing_length infinity_length finite_chart infinity_chart single_zero at_infinity \
            tower_rank cover_length degree_from_intersections path_count; do
  grep -Eq "^'Physical\\.$name' depends on axioms: \\[propext(, Classical.choice, Quot.sound)?\\]$" "$build/report"
done
echo "Lean checks passed."
