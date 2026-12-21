#!/usr/bin/env bash
# Run from the project root. Use FC's dependencies without changing that checkout.
set -euo pipefail
export FC=${FC:-"$HOME/lean/formal-conjectures"}
lean/run.sh --version
for name in Moment Pair Signs Transform Angles Grouping Nine; do
    echo "Checking $name"
    lean/run.sh -o "lean/$name.olean" "lean/$name.lean"
done
