#!/bin/sh
# Re-runs every computational sanity check quoted in proof.md / README.md. None of them is needed for the proof.
set -e
cd "$(dirname "$0")"
gcc -O2 -fopenmp -o check_bound check_bound.c
for n in 1 2 3 4 5 6 7 8; do ./check_bound 4 $n; done      # n=8: about a minute on 32 threads, ~1 GB
for n in 1 2 3 4 5 6 7 8; do ./check_bound 3 $n; done
for n in 1 2 3 4 5 6; do ./check_bound 5 $n; done
for n in 1 2 3 4 5; do ./check_bound 6 $n; done
python3 check_pickup.py
python3 ecc.py 5
echo "ALL CHECKS PASSED"
