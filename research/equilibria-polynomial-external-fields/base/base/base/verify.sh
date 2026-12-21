#!/usr/bin/env bash
# Run in the project root. All verification stays on at most four processors.
set -euo pipefail
export FC="${FC:-$HOME/lean/formal-conjectures}"
exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash -euc '
  python3 -B checks/check.py
  python3 -B checks/mutate.py
  bash lean/verify.sh
'
