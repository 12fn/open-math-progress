#!/bin/bash
# Runs the checks. Steps that need numpy, scipy or Lean are skipped with a message if these are missing.
# PYTHON may name another Python interpreter. See README.md.
set -eu
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
skipped=0
"$PYTHON" -B checks/check.py
"$PYTHON" -B checks/mutate.py
"$PYTHON" -B checks/region_check.py
if "$PYTHON" -c "import numpy, scipy" 2> /dev/null; then
  for f in recompute steps; do
    (cd audit-opus && "$PYTHON" -B "$f.py")
  done
  out=$(cd audit-opus && "$PYTHON" -B region.py)
  echo "$out"
  echo "$out" | grep -q "mismatches 0 " || { echo "FAIL: region.py reports a mismatch"; exit 1; }
  echo "PASS. Three referee programs (floating point)."
else
  echo "SKIPPED: the referee programs recompute.py, steps.py and region.py need numpy and scipy."
  skipped=1
fi
echo "NOT RUN HERE: audit-opus/optimise.py and checks/optimise_region.py take several minutes. Their outputs are in the .out files."
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  skipped=1
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
  skipped=1
else
  bash lean/check.sh
fi
if [ "$skipped" = 0 ]; then
  echo "ALL CHECKS PASSED (apart from the two long programs named above)."
else
  echo "THE CHECKS THAT RAN PASSED. Some steps were skipped, see above."
fi
