#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./run --version
for mod in Core Septic Images Bounds Arcs Main; do
  echo "Checking $mod"
  ./run -o "$mod.olean" "$mod.lean"
done
