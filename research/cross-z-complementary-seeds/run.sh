#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp"
targets=(60 66 70 72 76 84 88 92)
extended=(6 {8..164..4})
compile() {
    ./scope g++ -std=c++20 -O3 -Wall -Wextra "$1.cpp" -o "tmp/$1"
}
case "${1:-main}" in
 main)
    compile check
    ./scope tmp/check cert/targets.txt "${targets[@]}"
    ./scope python3 verify_report.py
    ./scope lean/check.sh
    ./scope python3 mutate.py
    ;;
 extended)
    compile check
    ./scope tmp/check cert/spectrum.txt "${extended[@]}"
    ;;
 produce|produce-extended)
    compile search
    if [[ $1 == produce ]]; then
        ./scope tmp/search "${targets[@]}" > tmp/targets.txt
        cmp tmp/targets.txt cert/targets.txt
    else
        ./scope tmp/search "${extended[@]}" > tmp/spectrum.txt
        cmp tmp/spectrum.txt cert/spectrum.txt
    fi
    ;;
 *) echo 'Usage: ./run.sh [main|extended|produce|produce-extended]' >&2; exit 2;;
esac
