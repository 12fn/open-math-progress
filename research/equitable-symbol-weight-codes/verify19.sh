#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR=.
exe=$(mktemp ./completion-check.XXXXXXXX)
trap 'rm -f "$exe"' EXIT
g++ -DWRITE_LIST -O3 -std=c++17 -Wall -Wextra -pedantic complete19.cpp -o "$exe"
"$exe" | cmp - resolutions19.txt
