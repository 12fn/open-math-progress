#!/bin/bash
set -eu
bash base/lean/run.sh --version
for name in Basic Prices Jobs; do
    bash base/lean/run.sh -o "lean/$name.olean" "base/base/lean/$name.lean"
done
for name in Fill Tail Extend Ratio Effective Fluid Attain; do
    bash base/lean/run.sh -o "lean/$name.olean" "base/lean/$name.lean"
done
