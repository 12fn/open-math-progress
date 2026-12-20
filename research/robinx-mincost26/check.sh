#!/bin/bash
# Offline verification from project root, no solver or build of the search.
set -euo pipefail
mkdir -p .tmp
export TMPDIR=$PWD/.tmp PYTHONDONTWRITEBYTECODE=1
(cd data && sha256sum -c SHA256SUMS)
python3 check.py
python3 check_tree.py
python3 - <<'PYTHON'
if not (11712-10850 == 862 and 11712*100 < 108*10850
        and 10850-10724 == 126 and 4907*15521 < 20000*3809 < 4909*15521):
    raise SystemExit("comparison error")
PYTHON
g++ -std=c++17 -O2 -Wall -Wextra verify.cpp -o .tmp/verify
xz --threads=1 -dc cert/tree.txt.xz | .tmp/verify 10850 cert/schedule.xml
python3 mutate.py --cpp .tmp/verify
if [ "${1:-}" = --lean ]; then bash lean/check.sh --mutate; fi
