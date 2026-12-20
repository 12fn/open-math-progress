#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p tmp
export TMPDIR="$PWD/tmp"
root=$PWD
dir=$(mktemp -d)
echo "Replaying in $dir"
g++ -O3 -std=c++20 search/pack.cpp -o "$dir/pack"
g++ -O3 -std=c++20 search/cheap.cpp -o "$dir/cheap"
cd "$dir"
mkdir cert
for k in 6 7; do
  python3 "$root/search/derive.py" "$k"
  cmp "cert/upper$k.json" "$root/cert/upper$k.json"
done
for v in {173..179} {163..167}; do
  k=6
  if ((v<170)); then k=7; fi
  ./pack "$v" "$k" > "cert/$v.txt"
  ./cheap "$v"
done
python3 -B "$root/check/lower.py" cert
python3 -B "$root/check/tree.py" cert
