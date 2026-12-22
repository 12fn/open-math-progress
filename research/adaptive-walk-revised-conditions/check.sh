#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 checks/check.py checks/certificate.json
python3 checks/mutate.py
python3 checks/generate.py | cmp - checks/certificate.json
bash lean/check.sh
