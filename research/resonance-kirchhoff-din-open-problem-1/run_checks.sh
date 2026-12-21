#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
python3 formula.py | cmp - certificates/stars.json
python3 explore.py | cmp - certificates/chains.json
python3 emit.py | cmp - lean/Certificates.lean
python3 check.py
python3 general.py
python3 mutate.py
bash lean/check.sh
