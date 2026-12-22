#!/bin/bash
# From this directory with dependencies.txt installed on PATH.
# Write everything into a fresh temporary directory, including copies of the code and sources.
# EARLIER is the folder of the earlier result.
set -euo pipefail
ulimit -v 3700000
ulimit -c 0
root=$(mktemp -d)
echo "Replaying in $root"
mkdir "$root"/{tmp,userdir,logs}
cp -R .. "$root/paper"
cp -R "${EARLIER:-../../ideal-triangulation-volume-gap}" "$root/earlier"
cp "$root"/paper/audit-opus/{ext_*.py,surv*.json} "$root"/paper/
cp {tables,frontier,stationary,strengthen,knotcheck,control}.py {10_32,12n_783}.json {rerun,safer,stop}.sh "$root/"
export PATH="$PWD/env/bin:$PATH"
cd "$root"
export ROOT="$PWD" TMPDIR="$PWD/tmp" HOME="$PWD/userdir" XDG_CACHE_HOME="$PWD/userdir/.cache" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for family in general oriented; do
 python -u frontier.py "$family" >"logs/$family"
 tail -2 "logs/$family"
done
bash rerun.sh
bash safer.sh
python tables.py >logs/tables
python stationary.py >logs/stationary
python knotcheck.py >logs/knots
python strengthen.py >logs/strengthen
(cd paper/audit-opus && for x in extgeom samevolume distinguish extknots; do python "$x.py" >"$ROOT/logs/$x"; done)
(cd paper && python ext_nonor.py 86900 >../logs/python-n && python ext_orient.py 89300 >../logs/python-o)
python control.py >logs/control
if [[ ${1:-} == limits ]]; then
 bash stop.sh
 for spec in "0.08698 2" "0.08699 1" "0.087 1"; do
  read -r b h <<<"$spec"
  tmp/stop "$b" n strip - 40 "$h" >"logs/stop-$b-$h" 2>&1
 done
 (cd paper/audit-opus && ./enumerate 0.0894 o strip - 40 1 >"$ROOT/logs/limit-o" 2>&1 && ./enumerate 0.08698 n strip - 40 1 >"$ROOT/logs/limit-n" 2>&1)
fi
echo "Completed in $root"
