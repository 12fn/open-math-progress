#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# Needs only Python 3.9 or later. With "all" it needs Python 3.10 or later.
# "sh check.sh" takes a few seconds. "sh check.sh all" adds the two searches
# and the referee's programs (about 10 seconds).
# PYTHON chooses the interpreter.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in verify example palm; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
  echo "$p.py agrees"
done
nice "$py" -B tables.py > new.out
diff CERTIFICATES.md new.out
echo "CERTIFICATES.md agrees with the lists"
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in books stars; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
    echo "audit/$p.py agrees"
  done
  cd ..
  # The searches print the same lists again.
  nice "$py" -B four.py | sed 's/\].*//; s/[^0-9 ]//g' > new.out
  diff rows12 new.out
  mkdir again
  cd again
  nice "$py" -B ../generate.py 8 9 10 11 13 14 15 16 > /dev/null
  for m in 8 9 10 11 13 14 15 16; do
    diff ../rows$m rows$m
  done
  echo "THE SEARCHES GIVE THE SAME LISTS"
fi
