#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR=.
exe=$(mktemp ./completion-list.XXXXXXXX)
trap 'rm -f "$exe"' EXIT
g++ -O3 -DWRITE_LIST -std=c++17 complete19.cpp -o "$exe"
"$exe" > resolutions19.txt
