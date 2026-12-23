#!/bin/bash
# Runs the checks, see README.md. Python 3 is enough for the first part. Set PYTHON to use another interpreter.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=
PY="${PYTHON:-python3}"
SKIPPED=""
have() { "$PY" -B -c "import $1" 2>/dev/null; }

"$PY" -B checks/verify_exact.py 16 5 | diff checks/results-exact.txt -
echo "verify_exact.py: passed, output as expected"
"$PY" -B checks/example.py | diff checks/example.txt -
echo "example.py: passed, output as expected"
"$PY" -B checks/not_alike.py | diff checks/not_alike.txt -
echo "not_alike.py: passed, output as expected"

# The altered statement must be rejected, with exit code 1 and this message.
code=0
out="$("$PY" -B checks/not_alike.py --altered)" || code=$?
echo "$out"
if [ "$code" -ne 1 ]; then echo "FAILED: the altered statement gave exit code $code"; exit 1; fi
case "$out" in *"STATEMENT REJECTED"*) ;; *) echo "FAILED: the altered statement was not rejected"; exit 1;; esac
echo "altered statement (wrong beta law): rejected, as it must be"

if have numpy && have scipy; then
  "$PY" -B checks/verify_definition.py 1 2 3 6 12 26 > /dev/null
  echo "verify_definition.py: passed, no error above the level"
else
  SKIPPED="$SKIPPED verify_definition.py(numpy,scipy)"
fi

if have mpmath; then
  cd audit-opus
  "$PY" -B ref_definition.py 10 | diff results-ref-definition.txt -
  echo "ref_definition.py: passed, output as expected"
  "$PY" -B ref_gaffke.py 16 | diff results-gaffke.txt -
  echo "ref_gaffke.py: passed, output as expected"
  "$PY" -B ref_width_n26.py | diff results-ref-width.txt -
  echo "ref_width_n26.py: passed, output as expected"
  cd ..
else
  SKIPPED="$SKIPPED audit-opus/ref_*.py(mpmath)"
fi

if [ -n "$SKIPPED" ]; then
  echo "SKIPPED, package missing:$SKIPPED"
  echo "ALL OTHER CHECKS PASSED"
else
  echo "ALL CHECKS PASSED"
fi
