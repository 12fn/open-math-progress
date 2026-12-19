#!/bin/bash
# Optional. Generate a new copy in a fresh subdirectory and compare the files.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
run=$(mktemp -d "$root/rebuild.XXXXXXXX")
echo "Rebuilding in $run"
cd "$run"
mkdir search certificate
export TMPDIR="$run" OMP_NUM_THREADS=4 OMP_THREAD_LIMIT=4
ulimit -v 11000000
g++ -O3 -std=c++17 -march=native "$root/search/aut.cpp" -o search/aut
./search/aut >search/aut.bin
python3 - <<'PY'
from pathlib import Path
p=Path("search/aut.bin").read_bytes()
with open("certificate/generators.txt","w") as out:
    for i in (174003,86425,48190,1301):
        print(*p[i*50:(i+1)*50],file=out)
PY
g++ -O3 -std=c++17 -march=native -fopenmp "$root/search/exact.cpp" -o search/exact
./search/exact 0 -1 1 | tee full.log
diff -r "$root/certificate" certificate
