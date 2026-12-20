#!/usr/bin/env bash
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
python3 -B lean/emit.py --check
exec systemd-run --user --scope -q -p MemoryMax=8G bash lean/run.sh "$@"
