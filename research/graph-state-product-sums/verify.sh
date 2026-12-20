#!/usr/bin/env bash
# Offline verification of the supplied files. Start in the project root.
set -eu
export PYTHONDONTWRITEBYTECODE=1
python3 check.py
python3 check_lower.py
python3 verify_batch.py
lean/run.sh
python3 mutate.py --lean
