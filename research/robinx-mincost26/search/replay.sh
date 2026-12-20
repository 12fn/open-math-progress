#!/bin/bash
# Run from the project root. Replay from a saved intermediate schedule.
set -euo pipefail
mkdir -p .tmp
export TMPDIR=$PWD/.tmp
python3 search/prepare.py > .tmp/input
cmp .tmp/input search/input
g++ -std=c++17 -O3 -mcpu=native search/walk.cpp -o .tmp/walk
g++ -std=c++17 -O3 -mcpu=native search/elite.cpp -o .tmp/elite-replay
.tmp/walk 123 .tmp/warm search/x2 0 0 5
cmp .tmp/warm search/x6
.tmp/walk 137 .tmp/coolsol .tmp/warm 14 12 5
cmp .tmp/coolsol search/x7
.tmp/elite-replay 57921 .tmp/replay .tmp/coolsol 13 0.5 55
python3 search/export.py .tmp/replay .tmp/replay.xml
cmp .tmp/replay.xml cert/schedule.xml
python3 check.py --solution .tmp/replay.xml
