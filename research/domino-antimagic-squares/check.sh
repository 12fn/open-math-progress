#!/bin/sh
# Rerun both checkers and redraw the boards in a temporary copy. Needs only Python 3.
set -eu
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -B check.py > new.out
diff check.out new.out
nice "$py" -B audit/check_layouts.py LAYOUTS.md > new.out
diff audit/check_layouts.out new.out
rm -r boards
nice "$py" -B draw.py
diff -r "$here/boards" boards
echo "ALL CHECKS PASS"
