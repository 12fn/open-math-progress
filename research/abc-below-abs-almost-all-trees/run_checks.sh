#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 verify.py
python3 threshold.py
python3 patterns.py
python3 mutate.py
bash lean/check.sh
python3 lean/mutate.py
