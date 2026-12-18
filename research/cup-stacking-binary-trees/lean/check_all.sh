#!/bin/bash
# Full re-check from the JSON certificates: regenerates the Lean data files and kernel-checks every file in
# dependency order (one file at a time; 13 minutes measured; needs about 340 MB in build/).
# Usage: ./check_all.sh            (regenerate + check everything)
#        ./check_all.sh nogen      (check only, keep the generated files)
set -e
cd "$(dirname "$0")"
if [ "$1" != "nogen" ]; then
  python3 gen/gen_direct.py
  python3 gen/gen_certs.py
  python3 gen/gen_mix.py 100
  python3 gen/gen_chain.py
  python3 gen/gen_asym.py
fi
if grep -rnE "\bsorry\b|native_decide|\badmit\b|implemented_by|^\s*axiom |@\[extern" Cup --include=*.lean | grep -v "no .native_decide\|no native_decide"; then
  echo "FORBIDDEN CONSTRUCT FOUND"; exit 1
fi
./mk.sh Cup/Defs.lean Cup/Small.lean Cup/Level.lean Cup/Shave.lean Cup/Cert.lean Cup/Mix.lean \
  Cup/StepIface.lean Cup/StepThm.lean Cup/ChainLemmas.lean \
  Cup/RoundingProof.lean Cup/Rounding.lean Cup/AsymData.lean Cup/StepArithDefs.lean Cup/StepArithNum.lean \
  Cup/StepArithA.lean Cup/StepArithB.lean Cup/StepArith.lean Cup/Graph.lean Cup/NotTwo.lean \
  Cup/Data/Direct.lean Cup/Data/Shave.lean Cup/Data/States.lean $(ls Cup/Data/Mix*.lean | sort -V) \
  Cup/Data/Chain.lean Cup/Data/GoodBase.lean Cup/Main.lean
echo "ALL FILES CHECKED"
