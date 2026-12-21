#!/bin/bash
# Check the archive's dependencies, portable compiles, controls and one
# complete recorded interval for each of the portable solver programs.
set -eu -o pipefail
mkdir smoke
python3 -B -m zipfile -e spectrum.zip smoke
cd smoke/spectrum
sha256sum -c --quiet sources.sha256
sed '/^bash replay.sh/,$d' from-source.sh | bash
cd fresh
sed '/^for g in 5 6/,$d' replay.sh | bash
cp ../../../census/g5-0000 ../../../census/g5-0020 ../../../census/g6-0031 census/
./run env HI=200 ./exact census/g5-0000 > tests.log
./run env HI=200 ./ix census/g5-0020 >> tests.log
./run env HI=200 ./skip census/g6-0031 >> tests.log
python3 -B - <<'PY'
from pathlib import Path
db={tuple(r[1:4]):r for r in map(str.split,open('../index.txt'))}
tests=list(map(str.split,open('tests.log')))
assert len(tests)==3
for r in tests:
 assert r[:6]==db[tuple(r[1:4])][:6]
 print(*r)
assert 'PASS []' in Path('recheck.log').read_text()
print('Archive controls and sample intervals PASS')
PY
