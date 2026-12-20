#!/bin/bash
set -e
source env.sh
for f in Defs Small Level Shave Cert Mix StepIface StepThm ChainLemmas RoundingProof Rounding AsymData StepArithDefs StepArithNum StepArithA StepArithB StepArith Graph NotTwo Data/{Direct,Shave,States,Mix{0..20},Chain,GoodBase} Main; do
 checklean Cup/$f
done
