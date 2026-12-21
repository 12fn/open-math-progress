#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B check.py
python3 -B mutate.py
bash lean/check.sh
