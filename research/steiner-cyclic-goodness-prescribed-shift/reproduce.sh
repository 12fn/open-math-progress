#!/bin/bash
# Run from the project root with bash scope.sh bash reproduce.sh.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
(
  cd base
  python3 -B certify.py
  python3 -B check_text.py
)
python3 -B verify.py
python3 -B check9.py
python3 -B check15.py
python3 -B lean/generate.py | cmp lean/Joined.lean -
bash lean/check.sh
python3 -B check.py
