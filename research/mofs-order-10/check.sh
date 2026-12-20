#!/bin/bash
# Use search/launch ./check.sh [--full] to enforce the resource limit.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
python3 check_table.py
python3 check_vectors.py
for k in 26 33 36 39; do python3 check.py "cert/mofs$k" 10 "$k"; done
g++ -std=c++17 -O3 -Wall -Wextra check_max.cpp -o check_max
for k in 33 36 39; do ./check_max "cert/mofs$k" "$k"; done
for n in 10 14 18 22 26 30 34 38 42 46 50; do
    python3 extend.py "$n" mofs39 | python3 check.py /dev/stdin "$n" 39
done
if [[ ${1:-} == --full ]]; then
    python3 mutation.py --lean
    for k in 33 36 39; do python3 maximal.py "cert/mofs$k" "$k"; done
    lean/check.sh
else
    python3 mutation.py
fi
