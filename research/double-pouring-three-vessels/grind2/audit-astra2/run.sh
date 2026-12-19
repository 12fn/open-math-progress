#!/bin/bash
# Run sequentially from the audit directory. Pin the command to four cores
# when requesting the optional replay of the submitted checkers.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE
ulimit -c 0
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != "--compare") ]]; then
    echo "usage: bash run.sh [--compare]" >&2
    exit 2
fi
sha256sum -c --quiet input.sha256
for exe in small divisor pull endpoints primes actual phase; do
    flags=()
    if [[ $exe == actual || $exe == phase ]]; then
        flags=(-fsanitize=signed-integer-overflow -fno-sanitize-recover=all)
    fi
    g++ -O3 -std=c++20 -Wall -Wextra "${flags[@]}" "$exe.cpp" -o "$exe"
done
python3 -B data.py >data.log
./small >small.log
./divisor >divisor.log
echo 'Deriving exclusions and enumerating reversals'
./pull <rows.dat >excluded.dat 2>pull.log
./pull deep >early.dat 2>early.log
python3 -B tables.py >tables.log
echo 'Testing short and long phases'
./phase >leaves.dat 2>phase.log
python3 -B combine.py >combine.log
python3 -B powers.py >powers.log
./endpoints <excluded.dat >endpoints.log
echo 'Testing concrete states'
python3 -B -u literal.py >literal.log
python3 -B -u samples.py >samples.log
python3 -B hand.py >hand.log
python3 -B stretch.py >stretch.log
python3 -B paths.py --generate >paths.log
python3 -B probe.py >probe.log
python3 -B -c 'from literal import gap, safe; ok=safe(gap<<11,512,14874854351257,48); print(ok); assert ok' >check49.log
python3 -B fixed.py >fixed.log
python3 -B fixed_tail.py >fixed_tail.log
python3 -B negative49.py >negative49.log
echo 'Checking all prime bands'
./primes <excluded.dat >primes.log
if [[ ${1:-} == "--compare" ]]; then
    echo 'Comparing to the supplied checkers'
    g++ -O2 -std=c++20 -pthread -fsanitize=undefined -fno-sanitize-recover=all ../check_chains.cpp -o supplied
    python3 -B compare.py ./supplied >compare.log
    python3 -B extra_class.py >extra_class.log
    g++ -O3 -std=c++20 -Wall -Wextra -fsanitize=signed-integer-overflow -fno-sanitize-recover=all ../check_reversals.cpp -o forward
    python3 -B suffix_compare.py >suffix_compare.log
    python3 -B sizes.py >sizes.log
    python3 -B regression.py >regression.log
    echo 'Running a staged copy of the supplied test suite'
    ( ulimit -v 1750000; bash replay.sh ) >replay.log 2>&1
fi
sha256sum -c --quiet input.sha256
echo 'All checks completed'
