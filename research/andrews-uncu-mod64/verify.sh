#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for test in check_small check_large check_literal mutate; do
    python3 "checks/$test.py"
done
./lean/verify
