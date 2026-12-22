#!/bin/bash
set -eu
bash lean/run.sh -o lean/Lee.olean lean/Lee.lean
for f in lean/gaps/G*.lean; do
    bash lean/run.sh "$f"
done
