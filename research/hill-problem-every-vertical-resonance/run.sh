#!/bin/bash
# Run from this directory via ./scope bash run.sh
set -eu
unset PYTHONOPTIMIZE
if [ "${1-}" != --check ]; then bash build.sh > build.log; fi
sha256sum -c SHA256SUMS
python3 -B verify.py > verification.new
cat verification.new
cmp verification.new verification.log
rm verification.new
python3 -B checks.py > checks.log
python3 -B crosscheck.py >> checks.log
cat checks.log
