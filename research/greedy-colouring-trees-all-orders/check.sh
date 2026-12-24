#!/bin/sh
# Rerun the checks, one process at a time and one thread. The programs are built in a new temporary folder; its name is printed, and it is not deleted.
# "sh check.sh" runs the rigorous programs of the proof and compares the picture; it needs g++ (C++17) and Python 3.
# "sh check.sh full" also runs the extra tests and the second check in double precision; this needs numpy.
# PYTHON chooses the interpreter for the full run.
set -u
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
py=${PYTHON:-python3}; mode=${1:-short}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
work=$(mktemp -d) || fail "no temporary folder"
echo "temporary folder: $work" >&2
nice python3 -I -B "$here/picture.py" > "$work/new.svg" || fail "picture.py stopped with an error"
cmp "$here/picture.svg" "$work/new.svg" || fail "picture.svg is not the output of picture.py"
echo "picture.svg agrees"
if [ "$mode" = full ]; then
    nice sh "$here/rigorous/run_all.sh" "$here" "$work" || fail "rigorous programs"
    echo "== check.py (second check, double precision)"
    nice "$py" -I -B "$here/check.py" || fail "check.py"
    echo "== plants.py (planted errors)"
    nice "$py" -I -B "$here/plants.py" || fail "plants.py"
    echo "== verify2.py"
    nice "$py" -I -B "$here/verify2.py" 100 3 || fail "verify2.py"
    echo "== test_rules.py"
    nice "$py" -I -B "$here/test_rules.py" 100 7 || fail "test_rules.py"
else
    nice sh "$here/rigorous/run_all.sh" "$here" "$work" quick || fail "rigorous programs"
fi
echo "CHECKS PASS"
