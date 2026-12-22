#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
./run.sh > logs/check.txt
cat logs/check.txt
./lean/check.sh > logs/lean.txt
cat logs/lean.txt
