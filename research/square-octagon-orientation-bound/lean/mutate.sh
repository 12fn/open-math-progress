#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
# Only feed the corrupted prefix to Lean, with no compiled output.
if report=$(sed -e 's/Fintype.card Triple = 145/Fintype.card Triple = 144/' -e '/^theorem triples /q' Count.lean | ./run.sh --stdin 2>&1); then
  echo "Unexpected acceptance" >&2
  exit 1
fi
echo "$report"
grep -Fq '(kernel)' <<< "$report"
grep -Fq 'Fintype.card Triple = 144' <<< "$report"
echo "PASS: kernel rejected the changed triple count"
