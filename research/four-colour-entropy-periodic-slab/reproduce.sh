#!/bin/sh
# Generate a fresh copy without modifying the checked-in certificate files.
set -eu
for p in search diagonal exact9; do
    g++ -std=c++17 -O3 -Wall -Wextra -fopenmp "$p.cpp" -o "$p"
done
d=$(mktemp -d ./regen.XXXXXXXX)
echo "Generating in $d"
(
    cd "$d"
    mkdir cert
    ../search F2 32
    ../search F5 36 5 2 1
    ../search F7 36 5 2 1
    ../exact9 > cert/moments
    ../diagonal 7 32
)
for f in cert/*; do
    cmp "$f" "$d/$f"
done
echo "Certificates match byte for byte."
