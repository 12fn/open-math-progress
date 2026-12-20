#!/usr/bin/env bash
# Run from this directory in the resource scope documented in RESULT.md.
set -euo pipefail
cd "$(dirname "$0")"
export FC=${FC:-~/lean/formal-conjectures}
export TMPDIR="$PWD"
python3 check.py certificate.txt
python3 mutate.py
python3 - <<'PY'
from pathlib import Path
import re
paper = Path("proof.md").read_text().split("~~~text\n")[1].split("~~~")[0]
certificate = Path("certificate.txt").read_text().split("W ")[0]
lean = []
for line in Path("lean/Rows.lean").read_text().splitlines():
    if "=>" in line and line.startswith("  | "):
        fields = re.match(r"  \| ([AB]),s(\d),\.([LH]) =>",line)
        if fields:
            prefix = " ".join(fields.groups())
    for body in re.findall(r"⟨(\d+,\d+,v\d+,v\d+,\d+)⟩",line):
        lean.append(prefix+" "+body.replace("v","").replace(","," "))
if paper != certificate or lean != certificate.splitlines():
    raise SystemExit("Certificate transcription mismatch")
print("PASS: paper, data file and Lean rectangle lists agree")
PY
./lean/run.sh Field.lean Model.lean Check.lean Rect.lean Rows.lean Optimum.lean \
  Vertices.lean Equiv.lean Edges.lean Sectors.lean Main.lean Trig.lean
./lean/mutate.sh
