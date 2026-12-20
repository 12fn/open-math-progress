#!/bin/bash
# gamma for n in range, mode $3 (z: 0 mandatory = gamma_e, a: 0 optional, i: gamma_i)
for n in $(seq $1 $2); do
  start=$(( (n+1)/2 )); [ $start -lt 1 ] && start=1
  for k in $(seq $start $n); do
    r=$(timeout 3000 nice -n 15 ./evd $n $k $3)
    if echo "$r" | head -1 | grep -q EXISTS; then echo "n=$n mode=$3 gamma=$k conj=$(( (n+4)/2 )) | $(echo "$r" | tail -1)"; break; fi
    if ! echo "$r" | head -1 | grep -q NONE; then echo "n=$n k=$k TIMEOUT"; break; fi
  done
done
