#!/usr/bin/env bash
# Run in the project root. Keep the shipped certificates untouched.
set -euo pipefail
export TMPDIR="$PWD/work"
mkdir -p work/rebuilt
g++ -std=c++17 -O3 -march=native -Wall -Wextra search.cpp -o work/search
: > work/rows
for s in 45 44 43 42 41 40 39; do
  work/search "$s" work
  if (( s >= 39 )); then
    c=1
    for n in 6 7 8 9; do
      if (( c > 0 )); then c=$(wc -l < "work/$s-$n.txt"); fi
      echo "$n $s $c" >> work/rows
    done
  fi
done
sort -k1,1n -k2,2rn work/rows > work/rebuilt/counts.txt
cp work/39-6.txt work/rebuilt/six.txt
python3 witness.py work work/rebuilt
for file in cert/*.txt; do cmp "$file" "work/rebuilt/${file##*/}"; done
echo "PASS regeneration"
