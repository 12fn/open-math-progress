#!/bin/bash
set -e
for n in 21 22 23 24; do
  for r in 0 1 2 3; do ./geng_g8 -c -d2 -D3 -tf $n $r/4 gen/n$n.$r.g6 2> gen/n$n.$r.log & done
  wait
done
echo DONE > gen/DONE
