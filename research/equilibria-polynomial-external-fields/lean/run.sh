#!/usr/bin/env bash
# Run from the project root under scope.sh.
set -euo pipefail
build=$(mktemp -d ./lean/objects.XXXXXXXX)
cleanup_build() {
  for obj in Local.olean Charts.olean Degree.olean Valuation.olean Finite.olean Bounds.olean report; do
    if test -f "$build/$obj"; then unlink "$build/$obj"; fi
  done
  rmdir "$build"
}
trap cleanup_build EXIT
source base/lean/env.sh "$build"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean base/lean/*.lean; then
  echo "Unexpected declaration or tactic" >&2
  exit 1
fi
test_unit() {
  echo "Checking $1/$2.lean"
  local root=$1 name=$2
  shift 2
  lean -j 3 -R "$root" "$@" "$root/$name.lean" >> "$build/report" 2>&1 || {
    cat "$build/report"
    exit 1
  }
}
for name in Local Charts Degree Valuation Finite; do
  test_unit base/lean "$name" -o "$build/$name.olean"
done
test_unit base/lean Cover
test_unit lean ExternalCharts
test_unit lean ExternalDegree
test_unit lean Bounds -o "$build/Bounds.olean"
test_unit lean ExternalFinite
cat "$build/report"
if grep -E 'warning:|error:' "$build/report"; then exit 1; fi
check_decl() {
  grep -Eq "^'$1\.$2' depends on axioms: \[propext(, Classical.choice)?, Quot.sound\]$" "$build/report"
}
for name in row_change parameter_length finite_chart pole_power infinity_chart infinity_unit \
            single_index tower_rank cover_length product_intersection degree_from_intersections \
            path_count extend_solution integral_test finite_algebra finite_quotient; do
  check_decl Mixed "$name"
done
for name in add_factor high_chart low_chart boundary_total bundle_degrees length_formula \
            path_count extend_solution degree_bound estimates_of_certificate finite_algebra; do
  check_decl External "$name"
done
echo "Lean checks passed."
