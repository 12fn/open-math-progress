#!/usr/bin/env bash
set -euo pipefail
mkdir -p work
export TMPDIR="$PWD/work"
exec systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 "$@"
