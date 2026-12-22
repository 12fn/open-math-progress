#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 geometry.py
python3 local.py
python3 ratios.py
python3 report.py
python3 mutate.py
python3 check.py
bash lean/run.sh lean/Blocks.lean
