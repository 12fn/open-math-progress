#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
./run.sh --version
for module in Faces Inject Count Root Glue Pack Limit; do
  echo "Checking $module"
  ./run.sh -o "$module.olean" "$module.lean"
done
