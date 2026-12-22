#!/bin/bash
# Runs every published check. Writes only to a temporary directory. Lean is the last step, see README.md.
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
new=$(mktemp -d)
trap 'rm -rf "$new"' EXIT
echo "== first proof: faces and mixed volume"
python3 -B check.py
python3 -B mutation_test.py
python3 -B make_certificate.py "$new/certificate.json"
cmp "$new/certificate.json" certificates/certificate.json
python3 -B lean/emit.py > "$new/Cases.lean"
cmp "$new/Cases.lean" lean/Cases.lean
echo "Certificate and Lean data rebuilt, identical."
echo "== second proof: 1128 solutions modulo a prime, and 54 for three by three sites"
python3 -B verify_fiber.py
python3 -B verify_fiber.py certificates/fiber_certificate_33.json
echo "== larger sizes: divisibility"
python3 -B check_table.py
echo "== Lean"
bash lean/check.sh
echo "ALL CHECKS PASSED"
