#!/bin/bash
# Run from anywhere; paths relative to this script.
cd "$(dirname "$0")"
set -e
run(){ python3 build.py "$@"; systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 env OMP_NUM_THREADS=4 ./bfs2 < "$4"; rm -f "$4"; }
run 10 1 small t.txt 0
run 10 1 small t.txt 1000
run 10 1 small t.txt 3000
run 11 1 small t.txt 0
run 11 1 small t.txt 2500
run 12 1 small t.txt 0
run 15 1 small t.txt 0
