#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes about ten seconds and needs only Python 3.9 or later.
# "sh check.sh all" goes on to 20 stones (about 15 seconds more, about 1 GB of memory).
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
if [ "${1:-}" = "all" ]; then
  nice "$py" -I -B check.py 20 > new.out || { cat new.out; echo "CHECKS FAILED"; exit 1; }
  diff audit/check-20.out new.out
  echo "check.py agrees up to 20 stones"
fi
echo "CHECKS PASS"
