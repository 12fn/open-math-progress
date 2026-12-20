#!/usr/bin/env bash
# Referee replay (audit-opus). Run from this directory. Caps: 4 threads, 6 GB virtual memory.
set -euo pipefail
ulimit -v 6000000
g++ -O3 -march=native -std=c++17 -pthread ref_search.cpp -o ref_search
g++ -O3 -march=native -std=c++17 brute.cpp -o brute
# 1. engine validation: brute force (no pruning) vs search on tiny cases
./brute 4 4; ./brute 4 5; ./brute 5 5
./ref_search 4 5 6 1; ./ref_search 5 5 14 1
# 2. analogues M_4, M_5 (upper via relaxation, lower via D_f witnesses)
DUMP_TOP=top4_6.txt ./ref_search 4 6 8 2; python3 ref_witness.py top4_6.txt 6 4
DUMP_TOP=top5_7.txt ./ref_search 5 7 17 2; python3 ref_witness.py top5_7.txt 7 5
# 3. main: R_n(39) for n=6..9 with min-score histogram (~26 min on 4 threads, ~0.8 GB)
./ref_search 6 8 42 4
./ref_search 6 9 39 4 six_ref.txt
cmp six_ref.txt ../cert/six.txt && echo "six-point table IDENTICAL to cert/six.txt"
# 4. lower bounds and structure
python3 ref_lower.py ../cert; python3 mut_lower.py; python3 ref_props.py
