#!/usr/bin/env bash
# Runs the checks. The last step needs Lean, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
for name in check_witness check_grid mutate convergence overlap; do
  echo "== checks/$name.py"
  "$PYTHON" -B "checks/$name.py"
done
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
echo "== lean/run.sh"
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean; then
  echo "A Lean file uses a forbidden word." >&2
  exit 1
fi
output=$(bash lean/run.sh 2>&1) || { echo "$output"; exit 1; }
echo "$output"
printf '%s\n' "$output" | "$PYTHON" -c '
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = set()
for line in sys.stdin:
    m = re.fullmatch(r"\x27([\w.]+)\x27 depends on axioms: \[(.*)\]", line.strip())
    if not m or not set(m[2].split(", ")) <= allowed:
        sys.exit("Unexpected Lean output: " + line)
    names.add(m[1])
if names != {"Ruin." + x for x in "Grigutis_Jankauskas seasonal8 seasonal9 counterexample".split()}:
    sys.exit("Unexpected theorem list")
'
echo "ALL CHECKS PASSED"
