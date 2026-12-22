#!/bin/sh
# Checks the constants, then the certificate. Optional argument: another certificate file.
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 TMPDIR="$PWD"
trap 'rm -f ./verify' EXIT
[ -f paths.txt ] || gzip -dkc paths.txt.gz > paths.txt   # the certificate is stored compressed
python3 constants.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all verify.cpp -o ./verify
./verify < "${1:-paths.txt}"
