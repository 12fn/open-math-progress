#!/usr/bin/env bash
# Runs the checks from this folder, without network. Needs Python 3.
# sympy, mpmath and Lean are optional; the script says what it skips.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
skipped=""
echo "== first arcs of the table in Theorem B, with altered data (floating point)"
"$PY" -B checks/flat_table.py
if "$PY" -c 'import sympy' 2> /dev/null; then
  echo "== spacetimes of items 6 to 9 (exact)"
  "$PY" -B checks/check_certificates.py checks/certificates.json
  echo "== altered certificates must be rejected"
  "$PY" -B checks/mutation_test.py | tail -n 1
  echo "== Theorem A: round shell (exact) and unequal forces (floating point), with altered statements"
  "$PY" -B checks/two_sided.py
else
  echo "SKIPPED: sympy is missing. The spacetimes of items 6 to 9 and Theorem A were NOT checked."
  skipped="$skipped the exact checks,"
fi
if "$PY" -c 'import mpmath' 2> /dev/null; then
  echo "== size of the error terms in item 5 (one sample, printed only)"
  "$PY" -B checks/bounce_check.py
else
  echo "SKIPPED: mpmath is missing. The sample for item 5 was not run."
  skipped="$skipped the sample for item 5,"
fi
if ! command -v lean > /dev/null; then
  echo "SKIPPED: lean is not on the path. The Lean file was NOT checked."
  skipped="$skipped the Lean file,"
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "SKIPPED: no formal-conjectures checkout found. Set FC to its place. The Lean file was NOT checked."
  skipped="$skipped the Lean file,"
else
  echo "== Lean file (linear algebra only)"
  if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/LayerAlgebra.lean; then
    echo "The Lean file uses a forbidden word." >&2
    exit 1
  fi
  output=$(bash lean/run.sh 2>&1) || { echo "$output"; exit 1; }
  echo "$output"
  printf '%s\n' "$output" | "$PY" -c '
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = set()
for line in sys.stdin:
    m = re.fullmatch(r"\x27([\w.]+)\x27 (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line.strip())
    if not m or m[2] and not set(m[2].split(", ")) <= allowed:
        sys.exit("Unexpected Lean output: " + line)
    names.add(m[1])
if names != {"LayerAlgebra." + x for x in "kernel_of_nonneg zero_of_open sec_iff sec_strict zero_of_equality_moving".split()}:
    sys.exit("Unexpected list of theorems")
'
fi
if [ -z "$skipped" ]; then
  echo "ALL CHECKS PASSED"
else
  echo "THE CHECKS THAT RAN PASSED. Skipped:${skipped%,}"
fi
