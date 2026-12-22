#!/bin/bash
set -eu
sed 's/int end\[2\];/int end[2]{};/' paper/audit-opus/enumerate.cpp >tmp/safer.cpp
g++ -O2 -std=c++17 tmp/safer.cpp -o tmp/safer
for params in '0.0893 o' '0.0869 n'; do
 read -r b p <<<"$params"
 for mode in 1 2; do
  c=cert-$b-$p-$mode.txt
  echo "== $b $p heur $mode"
  tmp/safer "$b" "$p" strip "tmp/$c" 40 "$mode"
  cmp "tmp/$c" "paper/audit-opus/$c"
 done
done >logs/safer 2>&1
cmp logs/safer logs/cpp
