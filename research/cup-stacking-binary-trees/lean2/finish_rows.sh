#!/usr/bin/env bash
set -euo pipefail
source env.sh
python3 -B close_rows.py
for f in Climb $(cat tables.list) Reduction GraphGame Plates Flex Span; do
  checklean "$f"
done
date -u
python3 -B lowplan.py
python3 -B low_data.py
python3 -B low_close.py
for f in $(cat tile.list) Sources $(cat flex.list) $(cat short.list) $(cat lowtables.list) All Main; do
  checklean "$f"
done
