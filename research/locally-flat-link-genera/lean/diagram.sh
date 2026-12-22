#!/bin/bash
set -eu
bash lean/run.sh -o lean/Diagram.olean lean/Diagram.lean
for f in lean/pds/P*.lean; do
    bash lean/run.sh "$f"
done
