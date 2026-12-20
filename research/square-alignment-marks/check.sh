#!/bin/bash
# Run this script inside the requested systemd user scope, see RESULT.md.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_grid.py
python3 -B print_marks.py | cmp - MARKS.md
python3 verify_bound.py
python3 verify_mix.py
python3 independent.py
python3 mutate.py
bash lean/check.sh
bash lean/mutate.sh
echo 'All checks passed'
