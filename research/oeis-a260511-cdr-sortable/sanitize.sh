#!/bin/sh
# Optional extra run under ./run, using GCC's undefined behavior checks.
set -eu
work=$(mktemp -d ./ubsan.XXXXXXXX)
trap 'rm -f "$work/search" "$work/check" "$work/truth.bin" "$work/counts.txt"; rmdir "$work"' EXIT
g++ -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=all search.cpp -o "$work/search"
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o "$work/check"
"$work/search" "$work/truth.bin" > "$work/counts.txt"
cmp "$work/counts.txt" counts.txt
cmp "$work/truth.bin" truth.bin
"$work/check" counts.txt
