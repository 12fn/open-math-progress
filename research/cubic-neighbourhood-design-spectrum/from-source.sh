#!/bin/bash
# Portable full replay, including regeneration, from the small archive.
set -euo pipefail
unset LO HI
export LC_ALL=C
test -s index.txt
mkdir fresh
cp run build gen.cpp mass.cpp tally.cpp defs.hpp lower.hpp driver.hpp \
 exact.cpp ix.cpp skip.cpp controls.sh recheck.sh replay.sh batches.py certify.py fresh/
ln -s ../base fresh/base
cd fresh
chmod +x run build
bash replay.sh
./run python3 -B - <<'PY'
import certify
from pathlib import Path
reference=Path('../index.txt').read_text().splitlines()
replay=Path('index.txt').read_text().splitlines()
for rows in [reference,replay]:certify.verify(rows)
certify.require(all(x.split()[:5]==y.split()[:5] for x,y in zip(reference,replay,strict=True)), 'input mismatch')
print('Full replay passed')
PY
