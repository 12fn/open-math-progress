#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 lean/generate.py cert/mofs39 | cmp - lean/Mofs.lean
python3 lean/vectors.py | cmp - lean/Vectors.lean
for module in Mofs Defs Vectors Seed Border AllOrders Counts Upper; do
    echo "Checking $module"
    lean/run -o "$module.olean" "$module.lean"
done
