#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
export LEAN_PATH=.
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
export LEAN_NUM_THREADS=2
exec lean -j2 -s32768 "$@"
