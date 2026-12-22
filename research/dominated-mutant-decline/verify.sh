#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python=${PYTHON:-python3}
"$python" checks/independent.py
"$python" checks/check_extension.py
"$python" checks/check_counts.py
if "$python" -c 'import sympy, mpmath' 2>/dev/null; then
    "$python" audit-opus/ref_check.py
else
    echo "SKIP referee program (requires SymPy and mpmath)"
fi

export PATH="$HOME/.elan/bin:$PATH"
export FC=${FC:-"$HOME/lean/formal-conjectures"}
mutation=()
if ! command -v lean >/dev/null || [[ ! -r "$FC/lean-toolchain" || ! -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean" ]]; then
    echo "SKIP Lean proofs and Lean mutation (need Lean and built Mathlib under FC)"
elif command -v elan >/dev/null && ! elan toolchain list | grep -Fq "$(cat "$FC/lean-toolchain")"; then
    echo "SKIP Lean proofs and Lean mutation (FC toolchain missing locally)"
else
    log=$(bash lean/run.sh) || { printf '%s\n' "$log"; exit 1; }
    printf '%s\n' "$log"
    for t in decline harmonic_decline; do
        grep -Fxq "'Moran.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$log"
    done
    mutation+=(--lean)
fi
"$python" checks/mutation_test.py "${mutation[@]}"
