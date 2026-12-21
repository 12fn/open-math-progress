#!/bin/bash
# Run from this directory under the resource-limited scope in README.md.
set -eu
export PYTHONDONTWRITEBYTECODE=1
export FC="${FC:-$HOME/lean/formal-conjectures}"
bash checks.sh
bash base/lean_env.sh --version
for file in base/General.lean base/Counting.lean Frames.lean Shooting.lean Parity.lean Tail.lean
do
    bash base/lean_env.sh "$file"
done
echo "PASS all"
