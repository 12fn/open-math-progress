#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
py=${PYTHON:-python3}
export PYTHONOPTIMIZE=0
export PATH="$HOME/.elan/bin:$PATH"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export TMPDIR="$temp"
cxx=${CXX:-g++}
for p in small policy check; do
    "$cxx" -O3 -march=native -std=c++17 "checks/$p.cpp" -o "$temp/$p"
done
"$cxx" -O2 -std=c++17 audit-opus/mychk.cpp -o "$temp/second"
(
    cd "$temp"
    for n in 9 10 11; do
        if [[ $n == 11 ]]; then ./policy 11 3 >11.dag
        else ./small "$n" 2 >"$n.dag"
        fi
    done
    sha256sum -c "$src/checks/SHA256SUMS"
    for n in 9 10 11; do
        ./check "$n" "$n.dag"
        ./second "$n" "$n.dag"
    done
    "$py" -B "$src/checks/mutate.py" 9
)
if [[ -n ${KEEP_DAGS:-} ]]; then
    mkdir "$KEEP_DAGS"
    cp "$temp"/*.dag "$KEEP_DAGS/"
fi
"$py" -B checks/odd.py
"$py" -B checks/orders.py
"$py" -B audit-opus/five.py
version=$(cat lean/lean-toolchain)
if command -v elan >/dev/null && elan toolchain list | grep -Fq "$version"; then
    export ELAN_TOOLCHAIN="$version"
    bash lean/check.sh
elif [[ -x $HOME/.elan/bin/lean ]] || ! command -v lean >/dev/null; then
    echo "SKIP Lean (local $version unavailable)"
elif lean --version | grep -Fq 'version 4.33.1 '; then
    bash lean/check.sh
else
    echo "SKIP Lean (need $version)"
fi
echo 'Offline checks passed'
