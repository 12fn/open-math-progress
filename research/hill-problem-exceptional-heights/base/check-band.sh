#!/bin/bash
# Optional independent witness on the supplied positive-height band.
set -eu
export PYTHONDONTWRITEBYTECODE=1
(
  cd base/base
  python3 -B samples.py ascending
  python3 -B samples.py descending
  python3 -B enclose.py
  python3 -B crosscheck.py
)
(cd base && python3 -B directions.py)
