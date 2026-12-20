#!/bin/bash
# Run from the problem directory. No network or package installation needed.
set -euo pipefail
exec ./scope.sh bash -euo pipefail -c '
  case "$1" in
    all|cpp|lean) ;;
    *) echo "usage: bash replay.sh [all|cpp|lean]" >&2; exit 2 ;;
  esac
  if [ "$1" != lean ]; then
    flags=(-std=c++17 -O3 -Wall -Wextra -pedantic)
    g++ "${flags[@]}" verify.cpp -o verify
    python3 control.py
    python3 mutate.py
    g++ "${flags[@]}" search.cpp -o search
    ./search | cmp census.txt -
    echo "Search regenerated the certificate byte for byte."
  fi
  if [ "$1" != cpp ]; then
    cd lean
    ./run --version
    for name in Bishop Packing Events Compute Bounds; do
      echo "Checking $name"
      ./run -o "$name.olean" "$name.lean"
    done
    report=$(./run Main.lean) || { echo "$report"; exit 1; }
    echo "$report"
    grep -Fq "depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
    python3 negative.py
  fi
' replay "${1:-all}"
