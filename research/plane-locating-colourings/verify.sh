#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
python3 check.py | tee checks.log
python3 small.py | tee -a checks.log
g++ -std=c++17 -O2 -Wall -Wextra rank.cpp -o rank
./rank < certificates/rank.txt | tee -a checks.log
python3 mutate.py | tee -a checks.log
python3 audit.py <checks.log
