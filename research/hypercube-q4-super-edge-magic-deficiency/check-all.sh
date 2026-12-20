#!/usr/bin/env bash
# From the workspace root, with FC set to the formal-conjectures directory.
set -euo pipefail
: "${FC:?Set FC to the formal-conjectures directory}"
exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash -ec '
  python3 check.py
  python3 mutate.py
  python3 lean/test.py
'
