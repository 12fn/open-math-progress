#!/usr/bin/env bash
set -euo pipefail
python3 -B checks/formula.py | cmp - checks/table.csv
python3 -B checks/verify.py checks/table.csv
python3 -B checks/corrupt.py
