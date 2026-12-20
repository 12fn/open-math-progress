#!/bin/sh
set -eu
# The scope covers the entire run. The two Lean jobs run sequentially.
exec systemd-run --user --scope -q -p MemoryMax=8G -p CPUQuota=400% sh -eu -c '
    export PYTHONDONTWRITEBYTECODE=1
    python3 check.py
    python3 replay.py
    python3 tests.py
    sh lean/lean.sh --version
    sh lean/lean.sh -DwarningAsError=true lean/Lower.lean
    sh lean/lean.sh -DwarningAsError=true lean/Packing.lean
'
