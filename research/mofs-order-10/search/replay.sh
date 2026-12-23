#!/bin/bash
# Invoke from the page directory as search/launch search/replay.sh.
# Optional discovery replay, writes only into an isolated temporary directory.
set -euo pipefail
cd "$(dirname "$0")"/..
base=$PWD
out=$(mktemp -d "$base"/replay.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
mkdir cert
export TMPDIR="$out"
compile() {
    g++ -std=c++17 -mcpu=native -O3 -fopenmp "$base/search/$1.cpp" -o "$1"
}
compile orbits
./orbits 0 1 1 0 2 6 1 0 8 10 1 0 > cert/mofs26
cmp cert/mofs26 "$base"/cert/mofs26
compile clique
./clique 37
cmp cert/cand4 "$base"/cert/mofs33
cmp cert/cand5 "$base"/cert/mofs36
compile basis
./basis 4
python3 "$base"/search/reorder.py
compile v2
OMP_NUM_THREADS=3 ./v2 > cert/mofs39
python3 "$base"/check.py cert/mofs39 10 39
cmp cert/mofs39 "$base"/cert/mofs39
compile split
./split
python3 "$base"/search/vectors.py
for f in split24 H16 H20 H24 H28;do cmp "cert/$f" "$base/cert/$f";done
echo 'Discovery replay matched.'
