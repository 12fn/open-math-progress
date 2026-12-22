#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for check in examples timing one_step; do
    "${PYTHON:-python3}" -B "checks/$check.py"
done
bash lean/run.sh
