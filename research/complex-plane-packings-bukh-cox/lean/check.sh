#!/bin/bash
# Run from lean/. Generate no files outside this directory.
set -euo pipefail
ulimit -f 4600
./run --version
for mod in Quad Witness Existence Defs Bases Complete Bridge Model Orbit; do
    echo "Checking $mod"
    ./run -o "$mod.olean" "$mod.lean"
done
for mod in Negative Eight Twelve; do
    echo "Checking $mod"
    ./run "$mod.lean"
done
