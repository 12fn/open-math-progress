#!/usr/bin/env bash
# No external packages. Run from the audit directory or use bash audit-astra/search.sh
set -eu
cd "$(dirname "$0")"
export TMPDIR=$PWD
ulimit -v 1500000
compile_search() {
    g++ -O3 -std=c++17 -Wall -Wextra paths.cpp -o paths
    g++ -O3 -std=c++17 -Wall -Wextra ordered.cpp -o ordered
}
by_vertex() {
    ./paths "$1" "$2" > "p$1$2.txt"
}
by_label() {
    k=$1 m=$2 width=$3
    upper=$(( (((k+1)*(k+1)+1)/2)*m - 1 ))
    {
        for ((n=1;n<width;n++)); do ./ordered "$k" "$m" "$n"; done
        ./ordered "$k" "$m" "$width" 0 "$upper"
    } > "v$k$m.txt"
}
case "${1:-all}" in
  compile) compile_search ;;
  direct) by_vertex "$2" "$3" ;;
  sorted) by_label "$2" "$3" "$4" ;;
  all)
    compile_search
    for m in {1..4}; do by_vertex 4 "$m"; done
    for m in {1..2}; do by_vertex 6 "$m"; done
    for m in {1..9}; do by_label 4 "$m" 7; done
    for m in {1..3}; do by_label 6 "$m" 10; done
    for m in 4 5; do by_label 6 "$m" 9; done
    python3 -B summarize.py
    ;;
  *) exit 2 ;;
esac
