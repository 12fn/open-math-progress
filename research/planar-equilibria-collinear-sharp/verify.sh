#!/usr/bin/env bash
# Start in this directory. Use only the local Lean toolchain and existing library builds.
set -euo pipefail
export FC="${FC:-$HOME/lean/formal-conjectures}"
export TMPDIR="$PWD/lean"
exec systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash lean/run.sh
