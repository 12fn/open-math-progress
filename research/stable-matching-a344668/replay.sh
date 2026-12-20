#!/bin/bash
# Rebuild in memory, compare to the certificates, verify, and try mutations.
set -euo pipefail
cd "$(dirname "$0")"
python3 forest.py | cmp - cert/counts.txt
echo 'Forest count agrees'
python3 graphs.py | cmp - cert/graphs.txt
echo 'Packed graph computation agrees'
python3 check.py
python3 mutate.py
FC=${FC:-"$HOME/lean/formal-conjectures"} bash lean/run.sh
