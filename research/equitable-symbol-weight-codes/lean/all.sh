#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
python3 lean/gen.py
python3 lean/liftgen.py
python3 lean/blockgen.py
python3 lean/cyclic.py
python3 lean/framegen.py
python3 lean/unitgen.py
python3 lean/orbitgen.py
python3 lean/twin.py
python3 lean/cycledata.py
for name in Cert Frame UnitFrame TwinData Upper P12 P13 TestNat Mixed LiftData Lift D31Data C31Data BlockData OrbitData; do
    lean/run.sh -o "$name.olean" "$name.lean"
done
for file in lean/{Packing,Design31,D5,D20,D21,D25,D26,D31,C31,Field31,Field61,T*,U[0-9]*}.lean; do
    lean/run.sh "${file#lean/}"
done
for q in 19 22 23 24 27 28 29; do
    lean/run.sh -o "O${q}Data.olean" "O${q}Data.lean"
    lean/run.sh "O${q}.lean"
done
