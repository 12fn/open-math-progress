#!/bin/bash
set -euo pipefail
export LC_ALL=C TMPDIR="$PWD"
# Compile with GCC 13 or comparable. Stop on a failed process or malformed extract.
g++ -std=c++17 -O3 supportcheck.cpp -o supportcheck
g++ -std=c++17 -O3 big.cpp -o big
g++ -std=c++17 -O3 qpoly.cpp -o qpoly
g++ -std=c++17 -O3 kauffman.cpp -o kcheck
python3 force.py
for v in "${@}";do
    read -r goal cap < <(python3 - "$v" <<'PY'
import sys
v=int(sys.argv[1])
L=[list(map(int,l.split()[3:])) for l in open('forced') if int(l.split()[0])==v]
print(min(v-1+c[0]*c[1] for c in L),max(len(c)+1 for c in L))
PY
)
    echo "Checking $v black vertices, minimum score $goal, short-case limit $cap"
    ./supportcheck "$v" "$goal" "$cap" |sort -S 64M --parallel=1 -u > "supports$v"
    ./big "$v" forced <"supports$v" >"b$v.tmp" 2>"log$v"
    mv "b$v.tmp" "b$v"
done
