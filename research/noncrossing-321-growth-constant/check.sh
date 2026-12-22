#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" needs only Python 3.9 or later (a few seconds).
# "sh check.sh all" adds the referee's programs, which need mpmath (a few minutes).
set -eu
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
for p in brute blocks symmetry certificate relations; do
  nice "$py" -B $p.py > new.out
  diff $p.out new.out
done
echo "MAIN CHECKS PASS"
if [ "${1:-}" = "all" ]; then
  cd audit
  nice "$py" -B raw.py > new.out
  diff raw.out new.out
  nice "$py" -B rec.py 600 > new.out        # also writes a.pkl, used below
  diff rec.out new.out
  for p in he_rule extrap sym lattice; do
    nice "$py" -B $p.py > new.out
    diff $p.out new.out
  done
  # second.py imports extrap.py, whose own printout is dropped here.
  nice "$py" -B second.py | grep -v -e '^N' -e '^ ' > new.out
  diff second.out new.out
  # The last number on some lines is the running time, so it is removed.
  PB=2400 nice "$py" -B cert.py 240 420 21 tight \
    6.457862287591128550130933221016753293460421118 42 24 | sed 's/ [0-9]*s$//' > new.out
  sed 's/ [0-9]*s$//' cert_tight.out | diff - new.out
  echo "REFEREE PROGRAMS PASS"
fi
