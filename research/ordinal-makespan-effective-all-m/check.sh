#!/bin/bash
# From the project root, inside the resource scope documented in README.md.
set -euo pipefail
python3 -B examples.py | cmp - examples.json
python3 -B verify.py
python3 -B crosscheck.py
bash lean/check.sh
