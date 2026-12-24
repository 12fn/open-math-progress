#!/bin/sh
# The long simulations behind the two tables and Figure 1. A few minutes on one core and 1 GB of memory.
# Usage: long/run.sh OUTPUT_DIRECTORY      (needs a C++17 compiler; CXX selects it)
# The output should be identical to long/logs.
set -eu
out=${1:?give a directory for the output}
mkdir -p "$out"
here=$(cd "$(dirname "$0")" && pwd)
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
${CXX:-g++} -O2 -std=c++17 -o "$bin/firstfit" "$here/firstfit.cpp"
ff() { nice "$bin/firstfit" "$@"; }

for seed in 1 2 3 4; do
    for n in 6 8 9 10 12; do ff cycle $n 4000000 $seed; done
    ff cycle 40 1000000 $seed
    ff cycle 1000 20000 $seed
done > "$out/cycles.log"

for seed in 1 2 3 4; do
    ff path 40 1000000 $seed
    ff path 1000 20000 $seed
done > "$out/paths.log"

for seed in 1 2 3 4; do
    for d in 0.1 0.01 0.001; do ff interval $d 10000000 $seed; done
done > "$out/interval.log"

# the case of Figure 5 of Fleurke and Dehling: 2 delta = 0.01 and 100000 points, 30 runs
for seed in 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40; do
    ff interval 0.01 100000 $seed
done > "$out/figure5.log"

{
    echo "# n, first layer, last layer, mean density of the centre site"
    ff centre 5 4000 100000 2
    ff centre 25 4000 20000 4
} > "$out/centre.log"
echo "written to $out"
