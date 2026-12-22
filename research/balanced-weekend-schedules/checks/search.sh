#!/bin/bash
# Compiles layers.cpp in a temporary folder and runs the searches of extension.md. THREADS defaults to 2.
set -eu
cd "$(dirname "$0")"
CXX="${CXX:-g++}"; THREADS="${THREADS:-2}"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
"$CXX" -O3 -march=native -std=c++17 -pthread -o "$work/layers" layers.cpp
expect() { # expected answer, then the arguments of the program
  want="$1"; shift
  got=$("$work/layers" "$@" "$THREADS" | tee "$work/out" | tail -n 1)
  if [ "${SHOW:-0}" = 1 ]; then cat "$work/out"; else echo "$got"; fi
  case "$got" in *"$want"*) ;; *) echo "FAIL: expected '$want'"; exit 1;; esac
}
"$work/layers" follow certificates/S8.txt certificates/S10.txt certificates/S8_D20.txt certificates/S10_D36.txt \
  certificates/S8_cap2.txt certificates/S10_cap2.txt random/*.txt
expect "minimum 8 when" 4 20 1 1
expect "minimum 24 when" 6 40 1 1
expect "no schedule with D <= 18" 8 18 0 0
expect "no schedule with D <= 18" 8 18 1 1
expect "minimum 20 when" 8 20 0 0
expect "minimum 20 when" 8 20 1 1
if [ "${1:-}" = ten ]; then
  SHOW=1 expect "no schedule with D <= 30" 10 30 1 0
  SHOW=1 expect "no schedule with D <= 34" 10 34 1 1
fi
echo "SEARCH PASSED"
