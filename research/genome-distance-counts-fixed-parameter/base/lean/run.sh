#!/bin/sh
# Compile the sources as one unit in memory. No olean files are written.
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
for src in base/lean/Kernel.lean lean/Chromosomes.lean lean/Aggregate.lean; do test -s "$src" || exit 1; done
cat base/lean/Kernel.lean lean/Chromosomes.lean lean/Aggregate.lean | sh base/lean/run.sh --stdin
