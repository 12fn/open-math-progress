#!/usr/bin/env bash
# Runs the checks from this folder. No network. PYTHON selects the interpreter, FC the Lean project (see lean/run.sh).
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
C=checks/certificates
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
skipped=""

echo "== The formulas against the definition of the model"
"$PY" -B checks/check_model.py
echo "== True for M <= 8: exact certificates"
"$PY" -B checks/check_small_M.py $C/M5.json $C/M6.json $C/M7.json $C/M8.json
echo "== False for M >= 9: explicit examples and finite parts of the proof"
"$PY" -B checks/check_all_M.py $C/failures.json
echo "== Every step of the ladder is needed"
"$PY" -B checks/check_forced.py $C/forced.json
echo "== One fixed error rate"
"$PY" -B checks/check_fixed_lines.py $C/fixed_lines.json
echo "== As many sites as detectors"
"$PY" -B checks/check_equal_sites.py
"$PY" -B checks/check_equal_sites.py --plant

echo "== Altered certificates must be rejected"
must_reject() {  # description, checker, altered file
  if "$PY" -B "$2" "$3" > "$tmp/out" 2>&1; then
    cat "$tmp/out"
    echo "FAILED: accepted although altered: $1" >&2
    exit 1
  fi
  if ! grep -q 'REJECTED' "$tmp/out"; then
    cat "$tmp/out"
    echo "FAILED: stopped for another reason: $1" >&2
    exit 1
  fi
  echo "rejected: $1 ($(sed 's/.*REJECTED: //' "$tmp/out" | tail -n 1))"
}
"$PY" -B - "$tmp" <<'PY'
import json, sys
t = sys.argv[1]
m8 = json.load(open("checks/certificates/M8.json"))
m8["cert"].pop(400)
json.dump(m8, open(t + "/M8.json", "w"))
f = json.load(open("checks/certificates/failures.json"))
assert f["points"][0]["points"][1]["best"] == [2, 2, 2, 2, 1]
f["points"][0]["points"][1]["best"] = [3, 2, 2, 1, 1]
json.dump(f, open(t + "/failures.json", "w"))
PY
must_reject "M = 8 with one line removed" checks/check_small_M.py "$tmp/M8.json"
must_reject "M = 9 with (2,2,2,2,1) replaced by (3,2,2,1,1)" checks/check_all_M.py "$tmp/failures.json"
(cd checks && MUT_TMP="$tmp" "$PY" -B mutation_test.py)

echo "== Tests of Theorem 7.1"
if "$PY" -c 'import mpmath' 2> /dev/null; then
  "$PY" -B checks/check_edge.py 18
else
  echo "SKIPPED: checks/check_edge.py needs mpmath."
  skipped="$skipped check_edge.py"
fi

echo "== The referee's programs"
"$PY" -B audit-opus/ref_values.py x
"$PY" -B audit-opus/ref_triangle.py
"$PY" -B audit-opus/ref_mutate.py
"$PY" -B audit-opus/ref_ext.py

echo "== Lean"
status=0
bash lean/run.sh || status=$?
if [ "$status" -eq 77 ]; then
  echo "SKIPPED: Lean"
  skipped="$skipped Lean"
elif [ "$status" -ne 0 ]; then
  echo "FAILED: Lean" >&2
  exit 1
fi

echo "Not run here: audit-opus/ref_large.py (four minutes), the scans for the open questions"
echo "(checks/fixed_line_scan.py, checks/near_diagonal_scan.py), and the search that found the"
echo "certificates (checks/search_small_M.py)."
if [ -n "$skipped" ]; then
  echo "ALL CHECKS THAT COULD RUN PASSED. SKIPPED:$skipped"
else
  echo "ALL CHECKS PASSED"
fi
