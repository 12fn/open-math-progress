#!/usr/bin/env bash
# Run from the target directory.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
python3 checks/constants.py
python3 checks/boxes.py | cmp - checks/tree.txt
python3 checks/read.py checks/tree.txt
python3 checks/mutations.py
python3 checks/values.py | cmp - checks/values.txt
cat checks/values.txt
