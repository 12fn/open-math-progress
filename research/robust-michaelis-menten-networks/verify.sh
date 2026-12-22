#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python_bin=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
(
    cd checks
    "$python_bin" test_exact.py --small
    "$python_bin" minimum.py
    if "$python_bin" -c 'import sympy' 2>/dev/null; then
        "$python_bin" branches.py
    else
        echo 'SKIP symbolic branch calculations (SymPy unavailable)'
    fi
)

FC=${FC:-"$HOME/lean/formal-conjectures"}
export PATH="$HOME/.elan/bin:$PATH"
if [[ ! -r "$FC/lean-toolchain" || ! -r "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean" ]]; then
    echo 'SKIP Lean (FC needs a toolchain file and built Mathlib)'
else
    # Invoke the installed toolchain directly. Elan shims can try to download it.
    version=$(cat "$FC/lean-toolchain")
    name="${version//\//--}"
    binary="${ELAN_HOME:-$HOME/.elan}/toolchains/${name//:/---}/bin/lean"
    if [[ ! -x "$binary" ]]; then
        echo "SKIP Lean (no local elan installation of $version)"
    else
        export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$FC/.lake/build/lib/lean"
        export LEAN_NUM_THREADS=2
        "$binary" --version
        "$binary" -j2 -M2000 lean/Robust.lean
    fi
fi
echo 'All enabled checks passed.'
