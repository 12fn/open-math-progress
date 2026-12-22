#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs Python 3.9 or later and NumPy (a few seconds).
# "sh check.sh all" adds the referee's programs, which also need SciPy,
# SymPy and mpmath (about 10 minutes).
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
# Compare numbers up to rounding, all other words exactly.
close() {
  nice "$py" -B - "$1" "$2" <<'PY'
import re
from sys import argv
a, b = (re.sub(r'[\[\](){},:]', ' ', open(f).read()).split() for f in argv[1:])
assert len(a) == len(b), argv[1]
for x, y in zip(a, b):
    if x != y:
        assert abs(float(x)-float(y)) <= 1e-6*(1+abs(float(x))), (argv[1], x, y)
PY
}
nice "$py" -B certify.py > new.out
diff certificate.out new.out
nice "$py" -B example.py > new.out
close example.out new.out
nice "$py" -B scalar.py 3.55 1 .995 .99 .985 > new.out
close scalar.out new.out
nice "$py" -B check_modes.py > new.out
close modes.out new.out
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  for p in algebra ivcheck; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
  done
  for p in vs_author degenerate hunt shrink recount crit; do
    nice "$py" -B $p.py > new.out
    close $p.out new.out
    echo "$p.py agrees"
  done
  nice "$py" -B compare.py 200 > new.out
  # The last two words of each line are the running time.
  sed 's/ [0-9]* s$//' compare.out > old.cut
  sed 's/ [0-9]* s$//' new.out > new.cut
  diff old.cut new.cut
  echo "REFEREE PROGRAMS PASS"
fi
