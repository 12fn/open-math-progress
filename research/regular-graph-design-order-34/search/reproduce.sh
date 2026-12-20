#!/bin/bash
# Optional provenance run. From the project root call ./run search/reproduce.sh
# to give the entire command one scope. Uses only one worker.
set -euo pipefail
for target in lift inv gen7 high genb bip; do
  g++ -std=c++20 -O3 -march=native "search/$target.cpp" -o "search/$target"
done
./search/lift 34 4 250000 1 | sed 's/ *$//' | cmp - cert/34.txt
while read -r p f l d; do
  ./search/inv "$p" "$f" "$l" "$d"
done < search/cases | cmp - cert/28.txt
./search/gen7 | cmp - cert/g7.txt
./search/genb | cmp - cert/bip.txt
./search/bip 1 0 2 <cert/bip.txt | cmp - <(gzip -dc cert/prices.gz)
./search/high 1 0 <cert/g7.txt
./search/bip 1 0 1 <cert/bip.txt
