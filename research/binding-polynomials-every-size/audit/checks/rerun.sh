#!/usr/bin/env bash
# Launch from the audit directory. Only needs C++17 and Python 3.10+.
set -euo pipefail
unset PYTHONOPTIMIZE
ulimit -v 2500000
export TMPDIR="$PWD" TEMP="$PWD" TMP="$PWD" PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d "$PWD/checks/recheck.XXXXXXXX")
cleanup_check_files() {
    for item in solve out volume; do
        if [[ -f "$work/$item" ]]; then unlink "$work/$item"; fi
    done
    rmdir "$work"
}
trap cleanup_check_files EXIT
for mode in random paper; do
    if [[ $mode == paper ]]; then
        extra=(-DPAPER)
        data=checks/paper_solutions.txt
    else
        extra=()
        data=checks/solutions.txt
    fi
    g++ -std=c++17 -O3 -Wall "${extra[@]}" checks/solve.cpp -o "$work/solve"
    "$work/solve" > "$work/out"
    cmp "$work/out" "$data"
    "${PYTHON:-python3}" -B checks/verify.py "$mode" < "$work/out"
done
g++ -std=c++17 -O3 -Wall -ftrapv checks/volume.cpp -o "$work/volume"
"$work/volume"
"${PYTHON:-python3}" -B checks/lists.py
"${PYTHON:-python3}" -B checks/lattice.py
