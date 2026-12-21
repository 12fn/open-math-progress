#!/usr/bin/env bash
set -euo pipefail
exec ./scope.sh bash -eu -o pipefail -c '
  python3 -B checks/verify.py
  bash lean/run.sh
'
