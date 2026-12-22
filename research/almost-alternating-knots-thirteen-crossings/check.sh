#!/bin/bash
# Full replay needs no knot libraries. Run in the collection's root.
set -euo pipefail
export TMPDIR="$PWD" LC_ALL=C PYTHONDONTWRITEBYTECODE=1
python3 extract.py
case "${1:-full}" in
 full)
    bash graphs.sh 3 4 5 6 7 8 9 10 11
    python3 - <<'PY'
from graphverify import sha,require
import json
M=json.load(open('graph_manifest.json'))
for i in range(3,12):
    file='supports'+str(i)
    require(sha(file)==M[file],'support set mismatch')
    print(i,sum(1 for _ in open(file)),sum(1 for _ in open('b'+str(i))))
PY
    ;;
 cached)
    g++ -std=c++17 -O3 qpoly.cpp -o qpoly
    g++ -std=c++17 -O3 kauffman.cpp -o kcheck
    ;;
 *) echo 'use full or cached'; exit 2;;
esac
python3 report.py
python3 mutants.py
python3 mutate.py
