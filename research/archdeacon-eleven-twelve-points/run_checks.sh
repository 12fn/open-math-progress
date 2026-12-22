#!/bin/bash
# Run from the project directory. Only lower-order searches are performed.
set -euo pipefail
mkdir -p tmp data
source local.sh
make -B search
./search tables 10 data/n | tee data/search.log
./search all 6 data/all | tee data/all.log
python3 -u checker.py all 4 5 6 | tee data/recount-all.log
python3 -u checker.py tables 4 5 6 7 8 9 10 | tee data/recount.log
python3 -u checker.py product 4 5 6 7 | tee data/product.log
python3 -u checker.py product 8 | tee data/product8.log
python3 -u plants.py | tee data/plants.log
python3 -u audit.py | tee data/audit.log
python3 -u mass.py 5 6 7 8 9 10 | tee data/mass.log
python3 -u restart_test.py | tee data/restart-test.log
g++ -std=c++20 -fopenmp -O2 -g -fsanitize=undefined,bounds-strict \
    -fno-sanitize-recover=all -Wall -Wextra search.cpp -o tmp/ubsan
{
    tmp/ubsan tables 10 tmp/san
    for n in {4..10}; do cmp "tmp/san$n.txt" "data/n$n.txt"; done
    echo 'sanitizer tables identical'
    tmp/ubsan all 6 tmp/sana
    for n in {4..6}; do cmp "tmp/sana$n.txt" "data/all$n.txt"; done
    echo 'sanitizer all identical'
} | tee data/sanitizer.log
