#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export FC=${FC:-$HOME/lean/formal-conjectures}
./run --version
files=(MetricTree Weights Cords Polynomial Balance Result Encoding)
for unit in "${files[@]}"; do rm -f "$unit.olean" "$unit.log"; done
for unit in "${files[@]}"; do
  echo "Checking $unit"
  ./run -o "$unit.olean" "$unit.lean" | tee "$unit.log"
done
if grep -Enw 'sorry|admit|native_decide|axiom|implemented_by|extern' *.lean; then exit 1; fi
python3 - <<'PY'
from pathlib import Path
import re
audit = {}
for unit in ['Result','Encoding']:
    for line in Path(unit+'.log').read_text().splitlines():
        match=re.fullmatch("'Quipu[.](.*)' depends on axioms: \\[(.*)\\]",line)
        if match:
            name,axioms=match.groups()
            if set(axioms.split(', '))-{'propext','Classical.choice','Quot.sound'}:
                raise SystemExit('Unexpected dependency for '+name)
            audit[name]=1
for name in ['prescribed','Tree.original','Tree.quadratic','Tree.peel','Tree.encodes',
             'Tree.decode','Tree.injective','Tree.literal']:
    if name not in audit:
        raise SystemExit('Missing audit for '+name)
print('Axiom audit passed')
PY
