#!/bin/bash
set -eu
bash lean/run.sh --version
for name in Basic Prices Jobs; do
    bash lean/run.sh -o "lean/$name.olean" "base/lean/$name.lean"
done
for name in Fill Tail Extend Ratio Effective Fluid Attain; do
    bash lean/run.sh -o "lean/$name.olean" "lean/$name.lean"
done
