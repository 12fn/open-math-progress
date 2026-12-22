#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python=${PYTHON:-python3}
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
"$python" -B checks/mutation_test.py
"$python" -B checks/examples.py
"$python" -B checks/routes.py
"$python" -B audit-opus/cert_check.py
"$python" -B audit-opus/potential_check.py
"$python" -B audit-slot/check_charges.py
echo "Skipping exploratory floating-point searches (NumPy and SciPy). All Python checks above are exact."
if command -v "${CXX:-g++}" >/dev/null; then
    build=$(mktemp -d "$PWD/.verify.XXXXXXXX")
    trap 'rm -f "$build/solver"; rmdir "$build"' EXIT
    TMPDIR="$build" "${CXX:-g++}" -std=c++17 -O2 audit-slot/exact_lp.cpp -o "$build/solver"
    "$build/solver" | "$python" -B audit-slot/verify_lp.py
else
    echo "Skipping regeneration and verification of slot LPs (no C++17 compiler)."
fi
export PATH="$HOME/.elan/bin:$PATH"
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean >/dev/null; then
    echo "Skipping Lean (no lean executable)."
elif command -v elan >/dev/null && [[ "$(command -v lean)" == "$(dirname "$(command -v elan)")/lean" ]] &&
    ! elan toolchain list | grep -F "$(cat lean/lean-toolchain)" >/dev/null; then
    echo "Skipping Lean (pinned toolchain missing locally)."
elif [[ ! -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Fin/Basic.olean" ]]; then
    echo "Skipping Lean (set FC to a formal-conjectures checkout with built Mathlib)."
else
    bash lean/check.sh
fi
echo "All enabled checks passed."
