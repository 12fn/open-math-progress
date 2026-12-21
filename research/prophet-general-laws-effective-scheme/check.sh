#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pids=()
for i in 0 1 2 3; do
    python3 -B verify.py "$i" &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
    wait "$pid" || failed=1
done
exit "$failed"
