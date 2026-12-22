#!/bin/bash
# Runs every check that the proofs rely on. Needs Python 3.10 or newer. The last step needs Lean, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

echo "== the explicit codes and the two-length minimum, h = 7, 8, 9, 11, 13"
python3 -B checks/check.py
python3 -B checks/mutation.py
mkdir "$work/certificates"
here=$PWD
(cd "$work" && python3 -B "$here/checks/generate.py")
diff -r certificates "$work/certificates"
echo "certificates rebuilt, identical"

echo "== refinements.md"
python3 -B checks/refinements.py

echo "== Lean"
bash lean/run.sh
echo "ALL CHECKS PASSED"
