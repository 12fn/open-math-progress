#!/bin/bash
# Run ./scope bash reproduce.sh from the problem directory.
set -eu
mkdir -p work
export TMPDIR="$PWD/work"
cxx=${CXX:-g++}
"$cxx" -std=c++17 -O3 certify.cpp -o work/certify
work/certify > work/new.bin
echo 'eef99a44152b74ab75aa19a7e934e360f91e344ef0102627b28b1be4d3553f9a  work/new.bin' | sha256sum -c -
[ -f cert/four.bin ] || cp work/new.bin cert/four.bin
cmp work/new.bin cert/four.bin
echo 'Regenerated certificate matches the recorded hash.'
"$cxx" -std=c++17 -Wall -Wextra -pedantic -O2 check.cpp -o work/check
work/check cert/four.bin cert/five.txt
python3 mutate.py
"$cxx" -std=c++17 -Wall -Wextra -pedantic -O3 independent.cpp -o work/independent
work/independent
