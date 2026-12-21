#!/usr/bin/env bash
# From the project root. Uses only local files and the installed dependencies.
set -euo pipefail
python3 check_order.py
python3 check_boxes.py
python3 mutate.py
cd lean
bash check.sh
bash mutate.sh
