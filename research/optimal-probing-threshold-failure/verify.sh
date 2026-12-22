#!/bin/bash
# Runs the checks, two to three minutes. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
skipped=0
(
  cd checks
  python3 -B check.py
  python3 -B bounds.py
  python3 -B mutate.py
  python3 -B unroll.py | cmp certificate.json -
  python3 -B ordered.py | cmp ordered.json -
  echo "Both certificates regenerated without change."
  python3 -B second_check.py
)
python3 -B audit-opus/three_state.py
if python3 -c "import numpy" 2> /dev/null; then
  python3 -B audit-opus/enclose.py
  python3 -B audit-opus/two_state.py
else
  skipped=1
  echo "REFEREE'S TWO PROGRAMS SKIPPED: they need numpy. checks/second_check.py covers the same examples."
fi
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null && [ -x "$HOME/.elan/bin/lean" ]; then PATH="$HOME/.elan/bin:$PATH"; fi
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
else
  bash lean/check.sh
  if [ $skipped = 1 ]; then echo "CHECKS PASSED, except for the two programs that need numpy."; else echo "ALL CHECKS PASSED"; fi
  exit 0
fi
echo "PYTHON CHECKS PASSED. The Lean file was NOT checked."
