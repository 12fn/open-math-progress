#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
(
    cd checks
    "$py" -B check.py | diff -u checks.txt -
    echo "Exact mesh tests and 32 certificates of 85 comparisons each passed."
    "$py" -B findstrip.py | diff -u strip.txt -
    echo "The search reproduced all 32 certificates."
    "$py" -B pairs.py
    "$py" -B counts.py
    "$py" -B explore.py | diff -u explore.txt -
    echo "The 27 sample counts for the angle conjecture agree."
)
if "$py" -B -c 'from pysat.solvers import Cadical153, Glucose4' 2>/dev/null; then
    (
        cd audit-opus
        "$py" -B - <<'PY'
from t3 import count, F
for pitch in (F(201,100), F(5,2), F(299,100)):
    assert count(pitch,(2,)*4)[:2] == (32,True)
assert count(3,(2,)*4)[0] == 128
assert count(F(5,2),(2,2,2,F(5,4)))[0] == 48
print("Optional referee checks passed for four pitches and a shorter top margin.")
from t7 import rectgrid, Gen
from itertools import product
for arm,expected in [(F(1,2),128),(3,16)]:
    mesh = Gen(*rectgrid(1,(arm,F(1,2),arm),(arm,arm)))
    solver = mesh.solver()
    assert len(mesh.pl)==7
    assert sum(solver.solve(mesh.assum(dict(zip(mesh.pl,word))))
               for word in product((0,1),repeat=7))==expected
print("Same-handed pair checked with equal lengths (128) and long outer arms (16).")
PY
    )
else
    echo "Skipped optional referee SAT checks (python-sat with Glucose4 and Cadical153 unavailable)."
fi
echo "Skipped Lean. There is no Lean formalization."
