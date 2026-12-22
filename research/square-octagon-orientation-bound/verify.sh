#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py
python3 mutate.py
bash lean/check.sh
bash lean/mutate.sh
