#!/bin/sh
# Rerun every check in a temporary copy, one process at a time.
# About 20 MB of generated tables are written there and deleted at the end.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
g++ -std=c++17 -O2 candy.cpp -o candy
nice ./candy
g++ -std=c++17 -O2 verify.cpp -o verify
nice ./verify
python3 -B summary.py > new.out
diff summary.txt new.out
cmp failures.csv "$here/failures.csv"
nice python3 -B raw.py > new.out
diff raw.txt new.out
cd audit
g++ -std=c++17 -O3 review_nim.cpp -o review_nim
nice ./review_nim > new.out
diff nim.log new.out
nice python3 -B stress.py
nice python3 -B compare.py
echo "ALL CHECKS PASS"
