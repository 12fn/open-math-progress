#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.10 or later.
# "sh check.sh all" adds the referee's programs, which need NetworkX and g++.
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in classify independent verify; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
# classify.py rewrites both lists.
diff "$here/classes4.txt" classes4.txt
diff "$here/classes5.txt" classes5.txt
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  g++ -O2 -std=c++17 -o enum enum.cpp
  : > new.out
  for n in 4 5 6 7 8; do nice ./enum 4 $n > s4 2>> new.out; done
  diff sets4.txt s4
  nice ./enum 5 6 > /dev/null 2>> new.out
  nice ./enum 5 7 > sets5_7.txt 2>> new.out
  nice ./enum 5 8 > sets5.txt 2>> new.out
  nice ./enum 5 9 > s9 2>> new.out
  diff enum.out new.out
  diff sets5.txt s9
  nice "$py" -B run.py .. sets5_7.txt > new.out
  diff run.out new.out
  nice "$py" -B dots.py .. > new.out
  diff dots.out new.out
  nice "$py" -B small.py > new.out
  diff small.out new.out
  echo "REFEREE PROGRAMS PASS"
fi
