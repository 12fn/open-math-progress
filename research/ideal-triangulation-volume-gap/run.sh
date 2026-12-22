#!/bin/bash
# Run every check except the optional Lean part. About one minute.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 check.py
python3 example.py
python3 two_bridge.py
python3 mutate.py
