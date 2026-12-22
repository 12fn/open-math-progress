#!/usr/bin/env bash
# Runs the checks. The last step needs Lean, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
python3 -B checks/mutate.py
python3 -B checks/changing_orders.py
python3 -B checks/quasiconcave.py
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  echo "PYTHON CHECKS PASSED. The Lean files were NOT checked."
  exit 0
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
  echo "PYTHON CHECKS PASSED. The Lean files were NOT checked."
  exit 0
fi
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean; then
  echo "A Lean file uses a forbidden word." >&2
  exit 1
fi
output=$(bash lean/run.sh 2>&1) || { echo "$output"; exit 1; }
echo "$output"
printf '%s\n' "$output" | python3 -c '
import re,sys
expected = {"propext","Classical.choice","Quot.sound"}
names = set()
for line in sys.stdin:
    m = re.fullmatch(r"\x27([\w.]+)\x27 (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line.strip())
    if not m or m[2] and not set(m[2].split(", ")) <= expected:
        sys.exit("Unexpected Lean output: "+line)
    names.add(m[1])
needed = {"Loads."+x for x in "formula witnesses gap failure table existsUnique curvature_id derivative_id".split()}
needed.update("Schedule."+x for x in "upper lower ascending representation convergence worst".split())
if names != needed:
    sys.exit("Unexpected theorem list")
'
echo "ALL CHECKS PASSED"
