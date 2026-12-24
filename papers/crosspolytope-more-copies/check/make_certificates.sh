#!/bin/sh
# Makes the certificates in check/cert again. Not a part of run.sh. Needs the SAT solver CaDiCaL (we used 2.1.2), xz, about 300 MB of disk space and half a minute.
# Usage: SOLVER=/path/to/cadical sh make_certificates.sh EMPTY_WORK_FOLDER
# Another version of the solver can give other certificates. That does not matter: run.sh checks the certificate, not how it was found.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$1
py=${PYTHON:-python3}
for name in h4 face3 face4; do
    "$py" -I -B "$here/formulas.py" $name > "$work/$name.cnf"
    code=0
    nice "$SOLVER" -q --lrat --no-binary "$work/$name.cnf" "$work/$name.raw" > /dev/null || code=$?
    [ $code -eq 20 ] || { echo "$name: the solver did not report 'unsatisfiable' (exit code $code)"; exit 1; }
    "$py" -I -B "$here/trim.py" "$work/$name.cnf" "$work/$name.raw" > "$work/$name.lrat"
    nice xz -9 -c "$work/$name.lrat" > "$here/cert/$name.lrat.xz"
    "$py" -I -B "$here/lrat.py" "$work/$name.cnf" "$here/cert/$name.lrat.xz"
done
