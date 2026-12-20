#!/usr/bin/env bash
# Run in lean2 with the Lean 4.33.1 + Mathlib checkout in FC.
set -euo pipefail
cd "$(dirname "$0")"
export OBJ=rebuild
test ! -L "$OBJ"
source env.sh
find "$OBJ" -type f -name '*.olean' -delete
date -u
lean --version
python3 -B gen.py
python3 -B primers.py
python3 -B upper.py
python3 -B upper.py --extra
python3 -B choose.py
python3 -B row_data.py
date -u
bash root.sh
date -u
for f in Export Replay Transport Descent Closure Heap Packed Bank Tall SmallData $(cat bank.list) Chains Columns Packing Exchange Groups Extra Design Donor Uniform Core Levels Inventory; do
  checklean "$f"
done
date -u
for i in 89 90 199 200 61 62 73 74; do
  echo "== Primer$i"
  lean -j1 "Primer$i.lean" -o "$OBJ/Primer$i.olean"
done
date -u
for f in Bands Plus TailReplay $(cat upper.list) Upper $(cat extraupper.list) ExtraUpper Segment Credit Top Prepare Half Assembly Large Buffer Kits Medium Finish Relay Near Waiting Deliver VeryTall Fingerprint Allocation Records Layer Cargo Seven; do
  checklean "$f"
done
date -u
for f in $(cat reserve.list) Ingredients $(cat records.list); do
  checklean "$f"
done
date -u
bash finish_rows.sh
date -u
