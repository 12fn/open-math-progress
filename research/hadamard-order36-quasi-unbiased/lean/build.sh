#!/usr/bin/env bash
set -eu
bash lean/run.sh -R lean -o lean/Data.olean lean/Data.lean
bash lean/run.sh "${1:-lean/Main.lean}"
