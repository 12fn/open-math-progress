#!/bin/bash
# Offline. Build and scratch files stay next to this script.
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
ulimit -v 2000000
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
build=$(mktemp -d "$PWD/.build.XXXXXXXX")
trap 'rm -f -- "$build/graph.so"; rmdir -- "$build"' EXIT
export ASTRA_LIBRARY="$build/graph.so"
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fPIC -shared graph.cpp -o "$ASTRA_LIBRARY"
if (( $# )); then
    # Optional inputs are for the checker alone. Controls use the shipped data.
    python3 -B -u referee.py "$@"
else
    python3 -B -u referee.py
    python3 -B -u sources.py
    python3 -B -u mutations.py
fi
