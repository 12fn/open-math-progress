#!/usr/bin/env bash
# Run from the directory containing this script.
set -euo pipefail
: "${FC:?Set FC to the supplied formal-conjectures directory}"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
scope() {
    systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-1 "$@"
}
python3 check.py < family.txt
python3 check_moments.py < moments.txt
scope python3 construct.py | cmp - family.txt
python3 lean/encode.py | cmp - lean/Data.lean
scope bash lean/build.sh
scope python3 lean/mutate.py
scope g++ -O3 -std=c++20 -Wall -Wextra fixed.cpp -o fixed
scope python3 mutate.py --fixed
scope python3 symmetry.py
