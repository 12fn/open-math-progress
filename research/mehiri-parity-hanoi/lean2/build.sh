#!/bin/bash
# Full rebuild of lean2 in dependency order (needs ../lean/olean from the read-only development).
# Kernel runs Run/*.lean take ~1-2 h total sequentially; set J for parallelism (default 4).
set -e
cd "$(dirname "$0")"
J=${J:-4}
for f in Comp CompStep Walk3 DataInt DataSym Sem4 EWLemmas LbSound Forms E3a E3b E3c E3 CompInv SymInst \
         IntInst SymOK Final PEBasic PEIndex PEFinish PEStep PELegs PEBranch StepSound; do
  echo "== $f"; ./lc.sh Mehiri2/$f.lean --olean
done
ls Mehiri2/Run/*.lean | xargs -P "$J" -I{} sh -c './lc.sh {} --olean || { echo "FAIL {}"; exit 255; }'
echo "== Main2"; ./lc.sh Mehiri2/Main2.lean --olean
echo "== axioms"; ./lc.sh scratch/AxMain.lean
