#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
{ for r in 281 282 303 1 7 22 283 286 280 319 287 360 279; do echo "1e-9,1e-6,1e-3 $r"; done
  for r in 857 301 15 60 105 1632 3 6 25 30 363 367 24 317 318 383 831 854 874 1647 23 278 6014; do echo "1e-3,1e-2 $r"; done; } |
 xargs -P4 -L1 sh -c 'TOLS=$0 ./venv/bin/python ww_audit.py bnb $1 >> bnb.jsonl 2>>bnb.err'
