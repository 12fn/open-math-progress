#!/bin/bash
# Run from the project directory in the resource scope specified in README.md.
set -euo pipefail
python3 -B vertices.py | cmp - certificates/vertices.tsv
python3 -B verify_vertices.py
python3 -B verify_types.py
sh lean/run.sh
