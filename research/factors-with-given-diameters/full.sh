#!/bin/sh
# The second check of the finite cases: a SAT solver writes a proof (LRAT) for each case, and lrat.py checks it.
# Then the same for eight cases that the proof by hand covers, as a test of that proof. About three minutes and 700 MB of temporary files.
# Needs Python 3.9 and CaDiCaL 2 (CADICAL=path). One process at a time.
set -u
py=${PYTHON:-python3}; sat=${CADICAL:-cadical}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'cd /; rm -f "$tmp/x.cnf" "$tmp/x.lrat" "$tmp/y.lrat"; rmdir "$tmp"' EXIT
one() {
    nice "$py" -I -B "$here/cnf.py" "$1" "$2" "$3" "$4" > "$tmp/x.cnf" || fail "cnf.py"
    r=$(nice "$sat" -q --lrat --no-binary "$tmp/x.cnf" "$tmp/x.lrat" | head -n 1)
    if [ "$r" = "s UNSATISFIABLE" ]; then
        p=$(nice "$py" -I -B "$here/lrat.py" "$tmp/x.cnf" "$tmp/x.lrat") || fail "$1 $2 $3 $4: $p"
        echo "$1 $2 $3 ; $4 : none, $p steps, $(($(wc -c < "$tmp/x.lrat") / 1000)) kB"
    else echo "$1 $2 $3 ; $4 : $r"; fi
}
echo "The 14 finite cases of PROOF.md:"
while read -r a b c n; do one "$a" "$b" "$c" "$n"; done < "$here/cases.txt"
sed '$d' "$tmp/x.lrat" > "$tmp/y.lrat"; echo "last proof without its last line: $("$py" -I "$here/lrat.py" "$tmp/x.cnf" "$tmp/y.lrat")"
awk 'NR%1000==500 && $2!="d"{$NF="";$(NF-1)=0} 1' "$tmp/x.lrat" > "$tmp/y.lrat"; echo "last proof with hints removed: $("$py" -I "$here/lrat.py" "$tmp/x.cnf" "$tmp/y.lrat")"
echo "Controls, one point more (must be satisfiable):"
one 5 6 6 8; one 4 7 7 9; one 3 8 8 10; one 5 7 7 11; one 6 6 7 11
echo "Cases that the proof by hand covers:"
one 6 6 6 8; one 3 9 9 11; one 4 8 8 10; one 5 7 8 11; one 6 6 8 11; one 6 7 7 11; one 5 8 8 12; one 7 7 7 12
echo "FULL RUN DONE"
