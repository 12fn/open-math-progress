#!/bin/bash
# Run in the checked-out audit-astra directory. Needs the supplied grind2 + grind3.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR=$PWD PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
compile(){ g++ -std=c++20 -Wall -O3 "$1.cpp" -o "$1"; }
submitted_tests(){
    bash replay.sh bands 3 >bands.log 2>&1 &
    band_job=$!
    bash replay.sh rest >rest.log 2>&1 || { wait "$band_job"; exit 1; }
    if [[ ${1:-} == all ]]; then local_tests; fi
    wait "$band_job"
    python3 -B inventory.py logs
}
local_tests(){
    for test in claims small margins phase19 lifting; do python3 -B "$test.py" >"$test.log"; done
    compile inverse
    ./inverse >inverse.bin 2>inverse.log
    ./inverse full >full.bin 2>full.log
    python3 -B fixed.py >fixed.log
    python3 -B mixed_local.py >mixed.log
    python3 -B powers.py >powers.log
    python3 -B longdata.py >rank_inputs
    compile long
    ./long <rank_inputs >long.log
    python3 -B controls.py >controls.log
    python3 -B odd.py chains >odd.log
    python3 -B congruence.py 12 10 11 >congruence.log
    python3 -B affine_fixed.py >affine_fixed.log
}
band_tests(){
    compile counts
    ./counts >counts.log
    python3 -B inventory.py >inventory.log
    bash oldlists.sh
    compile scan
    pids=()
    for k in 38 39 40; do ./scan "$k" "$k" >"scan$k.log" & pids+=("$!"); done
    ./scan 42 52 >scan42.log
    for pid in "${pids[@]}"; do wait "$pid"; done
    ./scan 41 41 1 >part41.1 & first=$!
    ./scan 41 41 2 >part41.2
    wait "$first"
    python3 -B split.py 41
    python3 -B controls.py scan
}
case ${1:-all} in
    submitted) submitted_tests ;;
    local) local_tests ;;
    bands) band_tests ;;
    all) submitted_tests all; band_tests ;;
    *) echo "usage: bash run.sh [submitted|local|bands|all]" >&2; exit 2 ;;
esac
