#!/bin/bash
# Runs the checks. The last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
python3 -B checks/check.py
python3 -B checks/check_comparison.py
python3 -B checks/mutation_test.py
python3 -B checks/two_loci.py
python3 -B checks/fixed_population.py
# Haplotypes at every mutation rate, and low mutation rates.
for f in check generate test_certificate test_models test_scaling; do
  python3 -B checks/all-rates/$f.py
done
# Genotypes at two loci, haplotypes at three. Four loci take longer, see README.md.
python3 -B checks/exact-ratio/grid.py
skipped=""
if python3 -c "import flint" 2> /dev/null; then
  for a in "2 1" "3 1" "2 2"; do python3 -B checks/exact-ratio/signs.py $a; done
else
  skipped="SIGN TESTS SKIPPED: python-flint is not installed. The proofs in genotypes-two-loci.md were NOT checked."
  echo "$skipped"
fi
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null && [ -x "$HOME/.elan/bin/lean" ]; then
  export PATH="$PATH:$HOME/.elan/bin"
fi
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."
else
  bash lean/check.sh
  if [ -n "$skipped" ]; then echo "$skipped"; echo "THE OTHER CHECKS PASSED"; else echo "ALL CHECKS PASSED"; fi
  exit 0
fi
[ -z "$skipped" ] || echo "$skipped"
echo "PYTHON CHECKS PASSED, except any that were skipped. The Lean files were NOT checked."
