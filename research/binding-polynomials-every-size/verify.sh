#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHON="${PYTHON:-python3}"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
echo "n  reduced volume  molecules (Bareiss elimination)"
"$PYTHON" -B checks/check.py 7
echo "n  reduced volume  molecules (determinant expansion)"
"$PYTHON" -B checks/independent.py
"$PYTHON" -B checks/verify_boundary.py
"$PYTHON" -B audit/checks/lattice.py
"$PYTHON" -B audit/referee_check.py
"$PYTHON" -B audit/cancellation.py
echo "Python checks passed."

skip_lean() {
    echo "SKIPPED lean/ThreeLists.lean (three-list lemma). $1"
    exit 0
}
command -v lean >/dev/null || skip_lean "Lean is missing from PATH."
[[ -n ${FC:-} && -f $FC/lean-toolchain ]] || skip_lean "Set FC to a built Mathlib project."
export ELAN_TOOLCHAIN="$(<"$FC/lean-toolchain")"
if command -v elan >/dev/null && ! elan toolchain list | grep -Fq "$ELAN_TOOLCHAIN"; then
    skip_lean "The project's Lean toolchain is not installed locally."
fi
export LEAN_PATH="$FC/.lake/build/lib/lean"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
[[ -f $FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Fintype/Fin.olean ||
   -f $FC/.lake/build/lib/lean/Mathlib/Data/Fintype/Fin.olean ]] || skip_lean "Mathlib is missing or unbuilt."
lean -j1 -M 3900 lean/ThreeLists.lean
echo "Lean checked the three-list lemma only."
