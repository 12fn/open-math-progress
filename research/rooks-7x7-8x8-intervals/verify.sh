#!/usr/bin/env bash
# Run from the project directory. No network or local build products needed.
set -euo pipefail
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash -euo pipefail -c '
  python3 -B generate.py | cmp - certificate.txt
  python3 -B check.py certificate.txt
  python3 -B mutate.py
  bash lean/run.sh --version
  python3 -B lean/audit.py
'
