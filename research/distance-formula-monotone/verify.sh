#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python=${PYTHON:-python3}
"$python" checks/verify.py
"$python" checks/mutate.py
"$python" checks/five_digits.py
"$python" checks/history.py
if "$python" -c 'import sympy, mpmath' 2>/dev/null; then
    "$python" audit-opus/check_opus.py | grep -E 'H signs|delta identity'
else
    echo 'SKIP optional referee calculations: need SymPy and mpmath'
fi
export FC=${FC:-"$HOME/lean/formal-conjectures"}
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lean >/dev/null || [[ ! -f "$FC/lean-toolchain" || ! -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
    echo 'SKIP Lean: need Lean and the built Mathlib in FC'
    exit 0
fi
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
if lean_path=$(command -v lean) && [[ -x "$(dirname "$lean_path")/elan" ]] &&
   ! "$(dirname "$lean_path")/elan" toolchain list | grep -F "$ELAN_TOOLCHAIN" >/dev/null; then
    echo "SKIP Lean: $ELAN_TOOLCHAIN is not installed"
    exit 0
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp lean/*.lean "$work/"
cd "$work"
export LEAN_PATH=".:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
lean --version
lean -j2 -o Local.olean Local.lean
lean -j2 -o Mean.olean Mean.lean
lean -j2 Distance.lean | tee axioms.txt
[[ $(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' axioms.txt) == 7 ]]
