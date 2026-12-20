#!/bin/bash
# Run all proof checks. The optional discovery program is separate.
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --inside-scope ]]; then
  exec ./scope bash check.sh --inside-scope
fi
python3 -B verify.py
python3 -B independent.py
python3 -B negative.py
python3 -B base/verify_bound.py 13 base/certificates/13.bound
python3 -B -c 'from base.independent import upper, src; upper(13, src/"13.bound", 58)'
bash lean-check.sh
echo 'All checks passed. The unrestricted optimum at order 13 is 58.'
