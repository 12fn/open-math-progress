#!/bin/sh
# Rerun every check in a temporary copy, one process at a time.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B stars.py > new.out
diff stars.txt new.out
cd audit
g++ -std=c++17 -O3 review_star.cpp -o review_star
nice ./review_star > new.out
diff stars.log new.out
nice python3 -B stress.py
echo "ALL CHECKS PASS"
