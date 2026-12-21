#!/bin/bash
set -euo pipefail
python3 -B series.py
python3 -B check.py
python3 -B audit.py
bash lean/check.sh
