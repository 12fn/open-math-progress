#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh        the certificates, the inequalities, whole graphs, and the referee's programs: about 10 seconds
#   sh check/run.sh all    also the long tests and the searches that found the certificates: about 5 minutes
# Needs Python 3.10 or later and a C++17 compiler. No packages, no network.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1
mode=${1:-short}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cp "$here/../paper/paper.tex" "$tmp/paper.tex"
cd "$tmp"
py="nice python3 -B"
compare() {                       # compare NAME DIRECTORY: new.txt against DIRECTORY/NAME.log
    if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS/$2"; cp new.txt "$LOGS/$2$1.log"; echo "$2$1.log: written"
    else diff "$here/$2$1.log" new.txt; echo "$2$1.log: output matches"; fi
}

$py table_from_paper.py paper.tex > table.txt
awk '{ if ($3 == "-") print $2; else print $2, $3 }' table.txt | diff columns.txt -
echo "the table in the paper is the one in columns.txt"
$py figure.py | cmp - "$here/../figure.svg"
echo "figure.svg: the labels shown are coprime along every link"
for name in example conjecture12 lemma independence strides stacked direct; do
    $py $name.py > new.txt; compare $name ""
done
$py labelings.py paper.tex > new.txt; compare labelings ""

cd referee
for name in strides indep small; do c++ -O2 -std=c++17 $name.cpp -o $name; done
$py conv.py
$py c12.py ../table.txt 400 > new.txt; compare c12 referee/
$py lemma.py > new.txt; compare lemma referee/
$py exc.py > new.txt; compare exc referee/
$py stackref.py > new.txt; compare stackref referee/
for s in 1 3 5 7; do nice ./strides $s proof; nice ./strides $s range 1 2500; done > new.txt; compare strides referee/
nice ./indep > new.txt; compare indep referee/
nice ./small > new.txt; compare small referee/

if [ "$mode" = all ]; then
    $py c12.py ../table.txt 2100 more > new.txt; compare c12-all referee/
    for s in 1 3 5 7; do
        nice ./strides $s range 107350 107979       # m = 511, 512, 513 for every r
        nice ./strides $s range 999980 1000003
        nice ./strides $s random 77 40
    done > new.txt; compare strides-all referee/
    $py mut.py > new.txt; compare mut referee/
    nice ./small more > new.txt; compare small-all referee/
    cd ../search
    $py rows.py > columns.txt
    cp ../conjecture12.py ../graphs.py .
    $py conjecture12.py > new.txt; diff "$here/conjecture12.log" new.txt; echo "search/rows.py: finds a table that passes the same test"
    $py build.py
    for f in stride1.json stride3.json stride5.json stride7.json seven.txt nine.txt eleven.txt; do cmp $f ../$f; done
    echo "search/build.py: rebuilds all seven certificate files exactly"
fi
echo "ALL CHECKS PASS ($mode)"
