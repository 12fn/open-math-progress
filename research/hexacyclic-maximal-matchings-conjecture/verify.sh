#!/usr/bin/env bash
# All verification is offline. No generation code is used by these checks.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export FC=${FC:-$HOME/lean/formal-conjectures}
python3 check/graph.py
python3 check/bounds.py
python3 check/ranks.py
python3 check/mutate.py
./lean/run.sh
python3 lean/mutate.py
