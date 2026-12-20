#!/usr/bin/env bash
# Run from the project root, within the memory-limited scope in RESULT.md.
set -euo pipefail
export TMPDIR=.
g++ -O3 -std=c++20 -Wall -Wextra check.cpp -o check
g++ -O3 -std=c++20 -Wall -Wextra makecert.cpp -o makecert
sha256sum -c SHA256SUMS
for k in 12 13 14; do
    gzip -dc "$k.bin.gz" | ./check "$k"
    ./makecert "$k" | cmp - <(gzip -dc "$k.bin.gz")
done
python3 mutation.py
