#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py
python3 check_example.py
python3 build_example.py | cmp - certificates/tree117.txt
python3 mutate.py
python3 generate.py | cmp - certificates/powers.txt
FC="${FC:-$HOME/lean/formal-conjectures}" bash lean/check.sh
