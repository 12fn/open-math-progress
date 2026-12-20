#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 construct.py | cmp - certificates/path.json
python3 construct_scout.py | cmp - certificates/scout.json
python3 mutation_test.py
./lean/check.sh
