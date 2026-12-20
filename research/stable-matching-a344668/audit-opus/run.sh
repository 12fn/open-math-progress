#!/bin/bash
# Reproduce the audit. Uses <=4 cores. Approx: brute n=4 ~6 min, MC ~3 min/core, exact n=5 ~2 s.
set -e; cd "$(dirname "$0")"
gcc -O2 -fopenmp -o brute brute.c; gcc -O2 -o exact exact.c; gcc -O2 -o mc mc.c; gcc -O2 -o lemmacheck lemmacheck.c
for k in 1 2 3; do ./brute $k full; ./brute $k fixed; done
OMP_NUM_THREADS=4 ./brute 4 fixed
for k in 1 2 3 4 5; do ./exact $k; done
./lemmacheck 4 2000000 5; ./lemmacheck 5 2000000 7
for s in 11 12 13 14; do ./mc 5 1000000000 $s > mc5_$s.out & done; wait
./mc 4 400000000 99 > mc4.out; python3 mcstats.py
