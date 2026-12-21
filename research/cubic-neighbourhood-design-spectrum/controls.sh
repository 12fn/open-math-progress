#!/bin/bash
set -euo pipefail
for x in 7 b; do
 g++ -O3 -std=c++20 -march=native base/search/gen$x.cpp -o gen$x
 test $x = 7 && name=g7 || name=bip
 ./gen$x | cmp - base/cert/$name.txt
done
