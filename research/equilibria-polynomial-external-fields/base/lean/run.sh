#!/usr/bin/env bash
# Called by verify.sh from the project root.
set -euo pipefail
build=$(mktemp -d ./lean/objects.XXXXXXXX)
cleanup_build() {
  for obj in Local.olean Valuation.olean report; do
    if test -f "$build/$obj"; then unlink "$build/$obj"; fi
  done
  rmdir "$build"
}
trap cleanup_build EXIT
source lean/env.sh "$build"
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
test_unit lean/Charts.lean
test_unit lean/Cover.lean
test_unit lean/Degree.lean
test_unit -o "$build/Valuation.olean" lean/Valuation.lean
test_unit lean/Finite.lean
cat "$build/report"
if grep -E 'warning:|error:' "$build/report"; then exit 1; fi
for name in row_change parameter_length finite_chart pole_power infinity_chart infinity_unit \
            single_index tower_rank cover_length product_intersection degree_from_intersections \
            path_count extend_solution integral_test finite_algebra finite_quotient; do
  grep -Eq "^'Mixed\.$name' depends on axioms: \[propext(, Classical.choice)?, Quot.sound\]$" "$build/report"
done
echo "Lean checks passed."
