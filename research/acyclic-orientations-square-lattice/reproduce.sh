#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
# Regeneration is optional. The checkers do not run either generator.
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 search/block.py | cmp - certs/block.txt
echo 'Block certificate reproduced'
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 search/generate.py 14 34 | cmp - certs/strip.txt
echo 'Strip certificate reproduced'
