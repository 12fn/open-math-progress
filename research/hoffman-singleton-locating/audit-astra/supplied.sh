#!/usr/bin/env bash
set -euo pipefail
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
ulimit -v 2500000
mkdir -p supplied
cd supplied
for file in check.py mutation.py compare_logs.py seven.txt certificate search verification.log; do
    if [[ ! -e $file ]]; then ln -s "../../$file" "$file"; fi
done
g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp ../../verify.cpp -o verify
python3 check.py > witness.log
cmp witness.log ../../check.log
python3 compare_logs.py > consistency.log
/usr/bin/time -v -o mutations.time python3 mutation.py > mutations.log
cmp mutations.log ../../mutation.log
echo 'Supplied witness and mutation logs matched'
OMP_NUM_THREADS=4 OMP_THREAD_LIMIT=4 /usr/bin/time -v -o run.time ./verify > run.log
LC_ALL=C sort run.log > run.sorted
LC_ALL=C sort verification.log > saved.sorted
cmp run.sorted saved.sorted
echo 'Replay output matched after sorting'
