#!/bin/bash
set -euo pipefail
# Reuse the independent coverage and price checks from the base.
# Pipe their residual graphs to the new exact solver.
for tag in 7 b; do
 sed 's/^#include "cover.hpp"/void exclude(const Graph\& a){for(U x:a)cerr<<x<<" ";cerr<<endl;}/' "base/verify$tag.cpp" |
  g++ -Ibase -O3 -march=native -std=c++20 -x c++ - -o "coverage$tag"
done
./coverage7 base/cert/g7.txt 2>replay7
gzip -dc base/cert/prices.gz | ./coverageb base/cert/bip.txt 2>replayb
test "$(wc -l <replay7)" = 21
test "$(wc -l <replayb)" = 188
./ix replay7 replayb
python3 -B base/audit-opus/refcheck.py base/cert/34.txt
