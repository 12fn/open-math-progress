#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
py=${PYTHON:-python3}
(
    cd checks
    "$py" check.py
    "$py" mutate.py
    "$py" four_phase.py
)
(
    cd audit-opus
    echo "Referee's polynomial checks"
    "$py" myverify.py
    if "$py" -c 'import numpy' 2>/dev/null; then
        echo "Optional three-page experiment (missing page only)"
        "$py" cycle.py 7/2
    else
        echo "SKIP three-page experiment (NumPy unavailable)"
    fi
)
(
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    mkdir "$tmp/checks" "$tmp/lean"
    cp checks/{build,tolean}.py "$tmp/checks/"
    (cd "$tmp/checks" && "$py" build.py >/dev/null && "$py" tolean.py)
    cmp checks/certificate.json "$tmp/checks/certificate.json"
    cmp lean/Data.lean "$tmp/lean/Data.lean"
    echo "Regenerated seven tables and Lean data match byte for byte"
)
bash lean/test.sh
