#!/bin/bash
# Run under ./scope from the workspace root.
set -euo pipefail
cd "$(dirname "$0")"
for module in Seeds Table Linear M{32,36,40,44,52,60,64,68,72,76,80,84,88,92,96,100} Spectrum; do
    echo "Checking $module"
    ./run.sh -o "$module.olean" "$module.lean"
done
