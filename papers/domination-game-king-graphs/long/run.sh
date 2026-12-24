#!/bin/sh
# Longer runs: two more boards, and the lemma for k = 12 to 16. About six minutes on one core.
# The 6 x 15 board alone takes about four minutes and 3.2 GB of memory.
# Usage: long/run.sh OUTPUT_DIRECTORY      (needs a C++17 compiler; CXX selects it)
# The output should be identical to long/logs.
set -eu
out=${1:?give a directory for the output}
mkdir -p "$out"
here=$(cd "$(dirname "$0")" && pwd)
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
${CXX:-g++} -O2 -std=c++17 -o "$bin/boards" "$here/../check/boards.cpp"
${CXX:-g++} -O2 -std=c++17 -o "$bin/count" "$here/../check/count.cpp"

: > "$out/count.log"
for k in 12 13 14 15 16; do
    nice "$bin/count" games $k 1 400 1 >> "$out/count.log"
    nice "$bin/count" games $k 2 100 2 >> "$out/count.log"
    nice "$bin/count" games $k 3 30 3 >> "$out/count.log"
    nice "$bin/count" games $k 4 200 4 >> "$out/count.log"
    nice "$bin/count" beam $k 5 50 >> "$out/count.log"
done
nice "$bin/boards" 3 30 18 24 > "$out/boards.log"
nice "$bin/boards" 6 15 18 27 >> "$out/boards.log"
echo "written to $out"
