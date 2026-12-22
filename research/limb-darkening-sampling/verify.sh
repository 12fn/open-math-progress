#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$PWD"
export PYTHONOPTIMIZE=0
(
    cd checks
    "$python" check.py certificate.json
    "$python" mutate.py
    "$python" produce.py | "$python" -c 'import check,json,sys; check.check(json.load(sys.stdin)); print("Fresh sampler output verified.")'
    "$python" sampler.py
    "$python" extension.py
    "$python" simulations.py
)
if "$python" -c 'import mpmath' 2>/dev/null; then
    (cd audit-opus && "$python" -c 'import ref_jacobian as j; assert j.worst < 1e-20')
else
    echo "SKIP referee finite-difference Jacobian check (mpmath missing)."
fi
if ! command -v lean >/dev/null; then
    echo "SKIP Lean proofs and axiom checks (lean missing)."
elif [[ -z ${FC:-} || ! -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]]; then
    echo "SKIP Lean proofs and axiom checks (set FC to a checkout with built Mathlib)."
elif command -v elan >/dev/null && [[ $(command -v lean) == "$(dirname "$(command -v elan)")/lean" ]] && ! elan toolchain list | grep -Fq "$(cat lean/lean-toolchain)"; then
    echo "SKIP Lean proofs and axiom checks (local toolchain missing)."
else
    bash lean/check.sh
fi
