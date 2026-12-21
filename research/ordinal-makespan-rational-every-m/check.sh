#!/bin/bash
set -euo pipefail
export FC=${FC:-"$HOME/lean/formal-conjectures"}
python3 -B examples.py | cmp - examples.json
python3 -B verify.py
bash lean/check.sh
