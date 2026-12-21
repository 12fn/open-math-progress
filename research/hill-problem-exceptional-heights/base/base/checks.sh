#!/bin/bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
(
    cd base
    python3 -B samples.py ascending
    python3 -B samples.py descending
    python3 -B enclose.py
    python3 -B crosscheck.py
    python3 -B negative.py
)
python3 -B directions.py
python3 -B denominators.py
python3 -B prefix.py
echo "PASS certified computation"
