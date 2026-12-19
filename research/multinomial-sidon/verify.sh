#!/bin/bash
# Run from anywhere. This uses no discovery program.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d ./verify-XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$PWD/$tmp"
flags=(-std=c++17 -O3 -Wall -Wextra -pedantic)
case "$(uname -m)" in
    aarch64) flags+=(-mcpu=native) ;;
    x86_64) flags+=(-march=native) ;;
esac
export SIDON_JOBS=${1:-1}
case "$SIDON_JOBS" in
    1) src=check_upper.cpp ;;
    2|3|4) src=check_parallel.cpp; flags+=(-pthread) ;;
    *) echo 'usage: bash verify.sh [1|2|3|4]' >&2; exit 2 ;;
esac
g++ "${flags[@]}" "$src" -o "$tmp/check_upper"
g++ "${flags[@]}" check_tables.cpp -o "$tmp/check_tables"
"$tmp/check_tables"
python3 check_data.py certs/instances.txt
python3 check_lower.py 17 96 certs/17.txt
python3 check_lower.py 18 119 certs/18.txt
python3 check_lower.py 19 134 certs/19.txt
python3 check_lower.py 20 160 certs/20.txt
python3 mutate.py "$tmp/check_upper" "$tmp/check_tables"
for row in '17 96' '18 119' '19 134' '20 160'; do
    read -r n u <<<"$row"
    echo "Checking prefix bounds at order $n"
    "$tmp/check_upper" "$n" "$u" "certs/$n.ub"
done
