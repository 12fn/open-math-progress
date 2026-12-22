#!/bin/bash
set -eu
bash lean/run.sh -o lean/Verify.olean lean/Verify.lean
for f in lean/L[0-9]*.lean; do
    bash lean/run.sh "$f"
done
bash lean/run.sh -o lean/Extra.olean lean/Extra.lean
for f in lean/batches/*.lean; do
    bash lean/run.sh "$f"
done
