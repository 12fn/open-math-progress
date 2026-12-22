#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
py=${PYTHON:-python3}
"$py" -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$py" checks/check_dove.py cert/dove.txt
"$py" checks/check_counts.py cert/coeff.txt
"$py" checks/ratios.py
"$py" checks/shoot.py
"$py" audit-opus/second/crosscheck.py
"$py" audit-opus/second/continuum.py
"$py" audit-opus/second/perturb.py
"$py" audit-opus/second/small.py | tail -2
if command -v g++ >/dev/null; then
    g++ -O3 -std=c++17 -ftrapv checks/convex.cpp -o "$work/convex"
    "$work/convex" | tail -1
else
    echo "Skipping independent second expansion (g++ unavailable)"
fi
"$py" checks/check_coeff.py cert/coeff.txt
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_NUM_THREADS=1
if command -v elan >/dev/null && [[ $(command -v lean || :) == */.elan/bin/lean ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
    if ! elan toolchain list | grep -Fq "$ELAN_TOOLCHAIN"; then
        echo "Skipping Lean and its mutation test (4.33.1 not installed)"
        "$py" checks/mutate.py
        exit 0
    fi
fi
if ! command -v lean >/dev/null || [[ ! -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
    echo "Skipping Lean and its mutation test (need lean and built Mathlib under FC)"
    "$py" checks/mutate.py
else
    export LEAN_PATH="$work:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
    lean --version
    for name in lean/{Fast,Weights,Pair,Gap,Time,Moran} audit-opus/First; do
        echo "Checking $name"
        lean -j1 -o "$work/${name##*/}.olean" "$name.lean"
    done
    "$py" checks/mutate.py --lean
fi
