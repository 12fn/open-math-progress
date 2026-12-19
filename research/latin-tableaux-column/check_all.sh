#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./lean/check.sh
python3 check.py certificates/box4.json
python3 mutation_test.py
python3 make_certificate.py | cmp - certificates/box4.json
echo 'PASS: certificate regenerated identically'
