#!/usr/bin/env bash
# Run the independent computations, single-threaded, with local outputs.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
ulimit -v 8000000
export TMPDIR="$PWD"
for name in counts tables branches infinity second sharp; do
    echo "Running $name.py"
    python3 -B -E -s "$name.py" > "$name.txt"
    cat "$name.txt"
done
