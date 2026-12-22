#!/bin/bash
set -euo pipefail
export TMPDIR="$PWD"
export PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++20 -Wall -Wextra -o check30 check30.cpp
python3 -B check30.py | ./check30
for program in check33 check34 check35 check36 check_design; do
    python3 -B "$program.py"
done
bash verify_small.sh
python3 -B finite.py 80
python3 -B check_local.py
echo 'All proof checks passed.'
