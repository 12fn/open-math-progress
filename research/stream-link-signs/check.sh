#!/bin/bash
# Run at the project root. FC points to a pre-built formal-conjectures tree.
set -eu
python3 verify.py
python3 mutate.py
python3 table_check.py
for f in Biomass Growth; do
  report=$(bash lean/check.sh "lean/$f.lean")
  printf '%s\n' "$report"
  grep -Fqx "'$f.reversal' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
done
