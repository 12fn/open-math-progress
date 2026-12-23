#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes a few seconds and needs only Python 3.9 or later.
# "sh check.sh all" adds the referee's program (about 70 seconds).
# PYTHON chooses the interpreter.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -B check.py > new.out
diff check.out new.out
echo "check.py agrees"
if [ "${1:-}" = "all" ]; then
  nice "$py" -B audit/fib.py > new.out
  diff audit/fib.out new.out
  echo "audit/fib.py agrees"
fi
echo "CHECKS PASS"
