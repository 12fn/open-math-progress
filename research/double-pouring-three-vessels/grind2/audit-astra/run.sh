#!/usr/bin/env bash
# Run from any directory. All generated files live under audit-astra.
# Independent calculations are sequential. No network access needed.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -v 2300000
sha256sum -c input.sha256
build() {
    g++ -O3 -Wall -Wextra -std=c++20 "$1.cpp" -o "$1" "${@:2}"
}
build histories
./histories > bins.dat
python3 -B bins.py > bins.log
python3 -B phases.py > phases.log
python3 -B data.py > families.in
build families -fsanitize=undefined -fno-sanitize-recover=all
./families <families.in >families.out 2>families.log
build primes
./primes >primes.log
python3 -B periods.py >periods.log
build graph
./graph diam >diam.log
python3 -B extra.py >extra.log
./graph samples >>extra.log
./graph 15 >graph.log
python3 -B hand.py >hand.log
python3 -B large.py >large.log
for size in 2 4 8; do
    python3 -B sweep.py "$size" >"sweep$size.log"
done
echo "Independent checks passed"
# Optional, only for reproducing and comparing the submission itself.
if [[ ${1:-} == --compare ]]; then
    temp=$(mktemp -d "$PWD/replay-XXXXXX")
    trap 'find "$temp" -mindepth 1 -maxdepth 1 -type f -delete && rmdir "$temp"' EXIT
    cp ../*.py ../*.cpp ../*.txt "$temp/"
    (cd "$temp"; python3 -B test.py) > replay.log 2>&1
    g++ -O3 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all ../check_chains.cpp -o reference
    python3 -B compare.py >compare.log
    bash trace-five.sh
    echo "Replay and differential checks passed"
fi
