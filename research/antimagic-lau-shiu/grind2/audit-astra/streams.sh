#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
build=$(mktemp -d "$PWD/run.XXXXXX")
trap 'rm -f "$build/readbin" "$build/large"; rmdir "$build"' EXIT
g++ -O3 -Wall -Wextra -std=c++17 -ftrapv ../large.cpp -o "$build/large"
g++ -O3 -Wall -Wextra -std=c++17 readbin.cpp -o "$build/readbin"
while read -r a b m; do
  "$build/large" "$a" "$b" "$m" | "$build/readbin" "$a" "$b" "$m"
done <<'CASES'
2 901 1203
4 901 1201
8 903 1203
2 901 1803
2 901 3599
8 901 3603
6 901 3603
6 1401 5603
4 2901 11603
4 2903 11611
CASES
