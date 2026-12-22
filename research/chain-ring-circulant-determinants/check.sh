#!/bin/sh
# Rerun both checks in a temporary copy, one process at a time.
set -eu
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -B check.py > new.out
diff check.out new.out
cd audit
nice g++ -std=c++17 -O2 circ.cpp -o circ
nice ./circ > new.out
diff circ.out new.out
echo "ALL CHECKS PASS"
