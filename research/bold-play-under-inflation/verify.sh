#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py
python3 mutate.py
for file in Bold Region; do
    log=$(bash lean/run.sh "$file.lean")
    printf '%s\n' "$log"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' <<<"$log")" -eq 2
done
# Both perturbed wagers are legal but too small to certify the separation.
sed -e 's/def sA : ℚ := .*/def sA : ℚ := 1\/1000/' \
    -e 's/def sB : ℚ := .*/def sB : ℚ := 1\/1000/' \
    -e '/^\/- A real fortune/,$d' lean/Bold.lean |
    { if log=$(bash lean/run.sh --stdin 2>&1); then
          echo 'kernel unexpectedly accepted altered bets'; exit 1
      fi
      if [ "$(grep -c 'decide.*failed' <<<"$log")" -ne 2 ]; then
          printf '%s\n' "$log"; exit 1
      fi
      echo 'Lean rejected both altered wagers.'
    }
# Independently certify why those tests must fail. For each replacement,
# valid holds and the strict separation goes in the opposite direction.
sed -e 's/def sA : ℚ := .*/def sA : ℚ := 1\/1000/' \
    -e 's/def sB : ℚ := .*/def sB : ℚ := 1\/1000/' \
    -e '/^theorem /s/ < mix/ > mix/' \
    -e '/^\/- A real fortune/,$d' lean/Bold.lean | bash lean/run.sh --stdin
echo 'Lean confirmed legality and strict reverse bounds for the two mutations.'
python3 - <<'PY'
from fractions import Fraction
import json, pathlib
p = pathlib.Path("proof.md").read_text()
table = [line.split('|')[-5:-1] for line in p.splitlines() if line.startswith('| \\((') and '0.' in line]
expected = [[Fraction(c[k]) for k in ('fortune','stake','lower7','upper15')]
            for c in json.loads(pathlib.Path('certificates.json').read_text())]
if [list(map(Fraction,row)) for row in table] != expected:
    raise ValueError('table disagrees with certificates')
print("Proof table matches certificates.")
PY
