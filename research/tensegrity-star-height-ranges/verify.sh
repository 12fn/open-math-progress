#!/bin/bash
# Runs the checks. The first part needs only Python 3. The optional part needs more, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export PYTHONPATH="$PWD:$PWD/checks"
for name in algebra ranges framework flex closure solver small_stars; do
  echo "== checks/$name.py"
  "$PY" -B "checks/$name.py"
done
echo "CHECKS OF THE MAIN RESULTS PASSED, and the exact signs for n = 28 to 33."
skipped=0
if "$PY" -c "import sympy, mpmath" 2> /dev/null; then
  echo "== checks/centre_bar.py"
  "$PY" -B checks/centre_bar.py 21
else
  skipped=1
  echo "SKIPPED checks/centre_bar.py (additions.md, section 1): needs sympy and mpmath."
fi
if "$PY" -c "import numpy, scipy, mpmath" 2> /dev/null; then
  echo "== checks/centre_bar_shapes.py"
  "$PY" -B checks/centre_bar_shapes.py
else
  skipped=1
  echo "SKIPPED checks/centre_bar_shapes.py (additions.md, section 1): needs numpy, scipy and mpmath."
fi
if "$PY" -c "import numpy, scipy" 2> /dev/null; then
  echo "== checks/null_vectors.py"
  "$PY" -B checks/null_vectors.py
else
  skipped=1
  echo "SKIPPED checks/null_vectors.py (PRIOR_WORK.md, the test of the 2008 paper): needs numpy and scipy."
fi
echo "NOT RUN HERE: checks/small_star_scan.py (numerical, about a minute), second-reading/star_motions.py (numerical, needs numpy) and the referee's programs in audit-opus/."
echo "There is no Lean step. No result on this page has a Lean proof."
if [ "$skipped" = 0 ]; then echo "ALL CHECKS PASSED"; else echo "PASSED, with the optional steps above skipped."; fi
