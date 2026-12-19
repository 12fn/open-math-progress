#!/bin/bash
set -eu
cd "$(dirname "$0")"
./run --version
./run -o Sidon.olean Sidon.lean
./run -o Upper.olean Upper.lean
./run -o Exact.olean Exact.lean
for file in Order*.lean; do
    ./run -s 65536 -o "${file%.lean}.olean" "$file"
done
for file in Test*.lean; do
    ./run -s 65536 "$file"
done
