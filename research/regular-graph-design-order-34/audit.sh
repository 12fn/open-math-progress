#!/bin/bash
# Run inside ./run, from this directory.
set -euo pipefail
for target in verify28 verify7 verifyb; do
  g++ -std=c++20 -O3 -march=native -Wall -Wextra "$target.cpp" -o "$target"
done
python3 check.py cert/34.txt 34
export FC="${FC:-$HOME/lean/formal-conjectures}"
cmp "$FC/lean-toolchain" lean/lean-toolchain
python3 lean/make.py --check
(cd lean && lean -j1 Order34.lean)
python3 mutate.py
./verify28 cert/28.txt
./verify7 cert/g7.txt
gzip -dc cert/prices.gz | ./verifyb cert/bip.txt
