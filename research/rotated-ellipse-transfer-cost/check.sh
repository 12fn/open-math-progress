#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.9 or later. It rechecks all interval bounds
# from the saved search results.
# "sh check.sh all" also repeats the search with g++ and runs those referee's
# programs whose output does not depend on library versions (SymPy, mpmath).
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice "$py" -B certify.py > new.out
diff certified.txt new.out
diff "$here/bounds.csv" bounds.csv
nice "$py" -B summarize.py > new.out
diff summary.txt new.out
diff "$here/map.svg" map.svg
nice "$py" -B brute.py > new.out
diff brute.txt new.out
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  # Last digits could differ with another compiler or processor.
  g++ -std=c++17 -O2 -o optimize optimize.cpp
  nice ./optimize path > new.out
  diff path.csv new.out
  nice ./optimize > new.out
  diff map.csv new.out
  echo "SEARCH REPEATED"
  cd audit
  for p in mirror iv hp; do
    nice "$py" -B $p.py > new.out
    diff $p.txt new.out
  done
  echo "REFEREE PROGRAMS PASS"
fi
