#!/bin/bash
# Run from this directory in the constrained scope given in README.md.
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
export PYTHONDONTWRITEBYTECODE=1
python3 -B expansion.py
bash base/base/lean_env.sh --version
for file in Tests.lean Axis.lean Count.lean base/Frames.lean base/Parity.lean base/base/General.lean base/Tail.lean
do
    echo "Checking $file"
    bash base/base/lean_env.sh "$file"
done
echo 'PASS paper supplements'
