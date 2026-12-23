#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes about a second and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -I -B check.py > new.out || { cat new.out; echo "CHECKS FAILED"; exit 1; }
diff check.out new.out
echo "check.py agrees"
nice "$py" -I -B figure.py > new.out
diff figure.svg new.out
echo "figure.svg agrees with figure.py"
echo "CHECKS PASS"
