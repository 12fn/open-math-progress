#!/bin/bash
P=python3
C=../cert
for k in $(seq 1 30); do
  [ -f $C/cert_k$k.json ] || { echo "k=$k: NO CERT"; continue; }
  nmax=$($P -c "import json,math;d=json.load(open('$C/cert_k$k.json'));a,N0,k=d['a'],d['N0'],d['k'];print(max(600,N0+a*(math.ceil(8*k/a)+5)))")
  m2max=$((6*k+40))
  nice timeout 1700 $P refcheck.py $C/cert_k$k.json $nmax $m2max
done
