#!/bin/bash
set -eu
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
bash lean/check.sh > lean/replay.txt
bash lean/diagram.sh > lean/diagrams.txt
bash lean/gaps.sh > lean/gaps.txt
python lean/literals.py
python lean/negative.py > lean/negative.txt
