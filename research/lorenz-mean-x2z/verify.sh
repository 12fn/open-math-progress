#!/bin/bash
# Quick checks, about a minute. Needs Python 3. See README.md. PYTHON=... chooses another Python.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
PY=${PYTHON:-python3}; skipped=0
have() { "$PY" -c "import $1" > /dev/null 2>&1; }
skip() { echo "SKIPPED: $1"; skipped=1; }
echo "== the bound for 1 < r <= 35.5, exact arithmetic"
"$PY" checks/check_sos.py checks/cert/{A,B,C,D,E,F,G,H,I,J}.json
echo "== the failure for r >= 35.8645, safe rounding"
if have numpy,flint; then "$PY" checks/check_orbit.py checks/cert/orbit.json 0.169359
else skip "check_orbit.py (Theorem 4) needs numpy and python-flint."; fi
echo "== symbolic algebra"
if have sympy; then "$PY" checks/check_hopf.py; else skip "check_hopf.py needs sympy."; fi
echo "== altered certificates must be rejected"
"$PY" checks/altered.py
have numpy,flint || skipped=1
echo "== the periodic orbit in floating point, an illustration"
if have numpy,scipy; then "$PY" checks/shoot.py; else skip "shoot.py needs numpy and scipy."; fi
echo "NOT RUN HERE: the Lean proof (bash lean/run.sh, about 15 minutes) and checks/mutation_test.py (a few minutes)."
if [ $skipped -eq 0 ]; then echo "ALL QUICK CHECKS PASSED"; else echo "PASSED, but some checks were skipped"; fi
