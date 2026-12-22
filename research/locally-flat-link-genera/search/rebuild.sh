#!/bin/bash
# Optional witness generation in an isolated scratch folder under the project.
set -eu
root="$PWD"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$root/deps:$root/search:$root${PYTHONPATH:+:$PYTHONPATH}"
work="$(mktemp -d "$root/rebuild.XXXXXXXX")"
echo "$work"
cd "$work"
ln -s "$root/sources" sources
ln -s "$root/results.csv" results.csv
for stage in extract form search lowersearch arf finalsearch full assemble lee_search; do
    python "$root/search/$stage.py" > "$stage.log"
done
python - <<'PY'
import json
for f in ('certificates.json','lee.json'):
    assert json.load(open(f))==json.load(open('../'+f)),f
    print('Matched',f)
PY
