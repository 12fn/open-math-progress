#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
# Build locally. No generated file outside this project is needed.
if [[ "${1:-}" != --scoped ]]; then
    exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash ./check.sh --scoped
fi
g++ -O3 -std=c++17 -Wall -Wextra checks/strip.cpp -o checks/strip
python3 checks/block.py < certs/block.txt
checks/strip < certs/strip.txt
python3 checks/signed.py < certs/strip.txt
python3 checks/mutate.py
