#!/bin/sh
# Run from this directory. Each program is independent of the generators.
set -eu
export PYTHONDONTWRITEBYTECODE=1
systemd-run --user --scope -q -p MemoryMax=6G python check.py
systemd-run --user --scope -q -p MemoryMax=6G python graph_check.py
systemd-run --user --scope -q -p MemoryMax=6G python mutate.py
systemd-run --user --scope -q -p MemoryMax=6G sh lean/run.sh
systemd-run --user --scope -q -p MemoryMax=6G sh lean/mutate.sh
echo 'All positive and negative checks passed.'
