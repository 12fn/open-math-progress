#!/usr/bin/env bash
# Optional. Run from the project root within the documented systemd scope.
set -eu
export TMPDIR=.
g++ -std=c++17 -O3 bases.cpp -o bases
./bases < instances.txt > pairs.txt
g++ -std=c++17 -O3 deeper.cpp -o deeper
grep -E '^(515|554|569|570|573|574|578|579|582|583|584|586) ' instances.txt |
    ./deeper 28 > paths.txt
python3 build.py
python3 batch.py
python3 find_lower.py
(cd lean && python3 render.py)
