#!/usr/bin/env bash
# Finds the graphs from scratch and writes cert/ into a new folder, given as argument.
# The proof does not need these programs.
set -euo pipefail
out=$(mkdir -p "${1:?name an output folder}" && cd "$1" && pwd)
cd "$(dirname "$0")"
for name in search complete reduce; do
  g++ -O3 -std=c++17 "$name.cpp" -o "$out/$name"
done
"$out/search" > "$out/cross.txt"
for n in 34 36 38 40; do
  "$out/complete" "$n" < "$out/cross.txt"
done > "$out/all.txt"
mkdir -p "$out/cert"
"$out/reduce" < "$out/all.txt" > "$out/cert/graphs"
here=$PWD
cd "$out"
"${PYTHON:-python3}" -B "$here/make.py"
