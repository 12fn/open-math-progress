#!/bin/bash
# Run ./scope bash reproduce.sh from the problem directory.
set -eu
mkdir -p work
export TMPDIR="$PWD/work"
cxx=${CXX:-g++}
"$cxx" -std=c++17 -Wall -Wextra -pedantic -O2 check.cpp -o work/check
work/check cert/four.bin cert/five.txt
python3 mutate.py
"$cxx" -std=c++17 -O3 certify.cpp -o work/certify
work/certify > work/new.bin
cmp work/new.bin cert/four.bin
echo 'Regenerated certificate matches byte for byte.'
"$cxx" -std=c++17 -Wall -Wextra -pedantic -O3 independent.cpp -o work/independent
work/independent
