#!/usr/bin/env bash
# Runs the checks. numpy and Lean are optional, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
skipped=""
"$PY" -B checks/check.py
"$PY" -B checks/mutate.py
"$PY" -B checks/exact_examples.py
"$PY" -B checks/hop_two.py
"$PY" -B checks/nearby_window.py
if "$PY" -c 'import numpy' 2> /dev/null; then
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 "$PY" -B checks/random_signals.py 16 4 2000 7001 | tee /dev/stderr | "$PY" -c '
import re,sys
m = re.search(r"second minimizer (\d+)", sys.stdin.read())
if not m or not 40 <= int(m[1]) <= 80:
    sys.exit("Unexpected number of second solutions, expected 40 to 80")
'
else
  echo "RANDOM SIGNALS SKIPPED: numpy is not installed."
  skipped="$skipped random-signals"
fi
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  skipped="$skipped lean"
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
  skipped="$skipped lean"
else
  if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean; then
    echo "A Lean file uses a forbidden word." >&2
    exit 1
  fi
  output=$(bash lean/run.sh 2>&1) || { echo "$output"; exit 1; }
  echo "$output"
  printf '%s\n' "$output" | "$PY" -c '
import re,sys
expected = {"propext","Classical.choice","Quot.sound"}
names = set()
for line in sys.stdin:
    m = re.fullmatch(r"\x27([\w.]+)\x27 (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line.strip())
    if not m or m[2] and not set(m[2].split(", ")) <= expected:
        sys.exit("Unexpected Lean output: "+line)
    names.add(m[1])
if names != {"ST."+x for x in "moment gram kernel open_failure two_optima not_ae paper_feasible".split()}:
    sys.exit("Unexpected theorem list")
'
  bash lean/run.sh --damaged
fi
if [ -n "$skipped" ]; then
  echo "THE CHECKS THAT RAN PASSED. NOT checked:$skipped"
else
  echo "ALL CHECKS PASSED"
fi
