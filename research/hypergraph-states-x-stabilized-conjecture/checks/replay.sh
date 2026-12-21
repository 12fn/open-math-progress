#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
python3 checks/make.py | cmp - checks/cert.json
python3 checks/mutate.py
