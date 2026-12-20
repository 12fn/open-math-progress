#!/bin/bash
# Peel-method exact check for trees too large for all-pairs BFS. Relative paths.
cd "$(dirname "$0")"
set -e
run(){ python3 build.py "$@"; systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 env OMP_NUM_THREADS=4 ./peel < "$4"; rm -f "$4"; }
run 12 1 small p.txt 0
run 15 1 small p.txt 0
run 15 1 small p.txt 12000
run 20 1 small p.txt 0
run 20 1 small p.txt 40000
