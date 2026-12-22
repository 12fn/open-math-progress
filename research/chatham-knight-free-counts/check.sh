#!/bin/sh
# Rerun every check in a temporary copy, one process at a time.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
python3 -B count.py 7 5
nice python3 -B brute.py > new.out
diff brute.out new.out
nice python3 -B check.py > new.out
diff check.out new.out
cd audit
g++ -std=c++17 -O3 raw.cpp -o raw
nice ./raw > new.out
diff raw.out new.out
for f in review certify structure stress compare; do
    nice python3 -B $f.py
done
echo "ALL CHECKS PASS"
