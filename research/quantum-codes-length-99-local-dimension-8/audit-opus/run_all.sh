#!/bin/bash
# exhaustive pure-distance runs, 3 workers each
run() { m=$1; s=$2; sym=$3; for w in 0 1 2; do taskset -c $((w+1)) ./dfs cols.txt $m $s $sym $w 3 & done; wait; }
echo "== m=42 s=6 (d>=7, k=85) full"; run 42 6 0
echo "== m=48 s=7 (d>=8, k=83) Frobenius reps"; run 48 7 1
echo "== m=48 s=7 (d>=8, k=83) full, no symmetry"; run 48 7 0
echo done
