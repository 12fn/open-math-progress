#!/bin/bash
set -eu
bash lean/build-base.sh
for name in Sparse Bounds Gap Deadline Envelope Strict Stabilize Vertices Tests Finite Rational Repeat Exact; do
    bash base/lean/run.sh -o "lean/$name.olean" "lean/$name.lean"
done
