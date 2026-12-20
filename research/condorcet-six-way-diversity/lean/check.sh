#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./run --version
for part in Majority Upper Finite Lower Case6 Case7 Case8 Case9 Results; do
  echo "Checking $part"
  ./run -s 65536 -o "$part.olean" "$part.lean"
done
