#!/bin/sh
# usage: sh check.sh   (Python 3.9 and a C++ compiler, about five seconds)
# Runs check.py and small_graphs.cpp and compares the output with check.out.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/out" "$tmp/small"; rmdir "$tmp"' EXIT
python3 check.py > "$tmp/out"
${CXX:-c++} -O2 -o "$tmp/small" small_graphs.cpp
"$tmp/small" >> "$tmp/out"
if [ "${1:-}" = write ]; then cp "$tmp/out" check.out; fi
diff check.out "$tmp/out"
cat check.out
echo "CHECK PASSED"
