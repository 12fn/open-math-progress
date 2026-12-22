#!/usr/bin/env bash
# Invoke from this directory under the memory scope documented in README.md.
set -euo pipefail
export TMPDIR=. OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bash check.sh | diff -u checked.txt -
echo 'Gamma enclosures reproduced'
python3 -B half.py | diff -u half.txt -
echo 'Stable enclosures reproduced'
E=../largest-spacing-best-choice
python3 -B $E/check.py $E/certificate.json | diff -u $E/checked.txt -
echo 'Certificate of the uniform-spacing page reproduced'
