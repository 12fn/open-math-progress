#!/bin/bash
# usage: mixpar.sh H0 H1 NPROC   (fast mode, one state per weight)
cd $(cd "$(dirname "$0")/." && pwd)
H0=$1; H1=$2; NP=$3
for r in $(seq 0 $((NP-1))); do
  MAXM=6 nohup (not included) mixgen.py $H0 $H1 mixc 1 1 1 $NP $r > mixpar_${H0}_${r}.log 2>&1 &
done
wait
