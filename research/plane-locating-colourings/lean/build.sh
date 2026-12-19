#!/bin/bash
# Execute from anywhere, given FC or with the user's default location.
set -eu
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}" PYTHONDONTWRITEBYTECODE=1
./run --version
python3 export.py
for module in Code Pencil Large Small Count Exclusion Geometry; do
    ./run -o "$module.olean" "$module.lean"
done
for q in 2 3 4 5 7 8 9 11 13; do
    ./run -o "Q$q.olean" "Q$q.lean"
done
./run Exact.lean
./run Mutation.lean
