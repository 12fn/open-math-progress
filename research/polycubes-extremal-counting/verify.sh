#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
python3 -B check_schemes.py
python3 -B check_counts.py
python3 -B mutate.py
