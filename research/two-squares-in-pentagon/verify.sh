#!/bin/bash
set -euo pipefail
python3 checks/check.py
python3 checks/mutate.py
lean/check.sh
lean/mutate.sh
