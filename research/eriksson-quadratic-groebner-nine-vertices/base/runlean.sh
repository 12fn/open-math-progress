#!/usr/bin/env bash
set -eu
python3 lean/emit.py --check
systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh "$@"
