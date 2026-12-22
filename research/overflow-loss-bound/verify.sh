#!/bin/bash
# Runs the checks. Needs Python 3 only, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
python3 -B checks/certify.py | diff checks/certificate.txt -
echo "certify.py: passed, output as expected"
python3 -B checks/crosscheck.py
python3 -B checks/refinements.py
echo "ALL CHECKS PASSED"
