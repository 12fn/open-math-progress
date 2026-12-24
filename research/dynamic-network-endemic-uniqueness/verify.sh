#!/bin/bash
# Checks this page. Needs only bash and Python 3 with numpy, scipy, sympy and mpmath; no network.
#   bash verify.sh        about 3 minutes: all exact certificates, the worked example, altered inputs, small samples of the numerical tests
#   bash verify.sh full   the same with the large samples and the slow matrix test; prints its running time
# One job runs at a time, on at most 4 threads and below 3 GB of memory.
set -euo pipefail
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
unset DATA_DIR
mode=${1:-quick}
if [ "$#" -gt 1 ] || { [ "$mode" != quick ] && [ "$mode" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 2; fi
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}; export PYTHON
if ! command -v "$PYTHON" >/dev/null 2>&1; then echo "missing tool: $PYTHON (set PYTHON=...)" >&2; exit 77; fi
for t in cmp sed grep mktemp; do if ! command -v "$t" >/dev/null 2>&1; then echo "missing tool: $t" >&2; exit 77; fi; done
if ! "$PYTHON" -c 'import sys; assert sys.version_info>=(3,9); import numpy,scipy,sympy,mpmath' >/dev/null 2>&1; then
  echo "missing tool: Python 3.9 or later with numpy, scipy, sympy and mpmath (pip install numpy scipy sympy mpmath)" >&2; exit 77
fi
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
start=$SECONDS; jobs=0
run(){ # program and arguments; shows the last line of a good run, everything of a bad one
  local t=$SECONDS
  if ! "$PYTHON" -B "checks/$1" "${@:2}" > "$tmp/out" 2>&1; then cat "$tmp/out"; echo "FAILED: $*"; exit 1; fi
  if ! tail -n 1 "$tmp/out" | grep -q 'ALL OK\|ALL PASS'; then cat "$tmp/out"; echo "FAILED (no final line): $*"; exit 1; fi
  jobs=$((jobs+1)); echo "ok  $* ($((SECONDS-t)) s)"
}
echo "Exact certificates and constants used by the proofs"
run check_nonexist.py
run check_uniq2.py
run check_bifcert.py
run check_g2.py
run check_remark.py
run check_n0.py
echo "Worked example, computed from the definition; the picture is drawn again and compared"
run example.py "$tmp/picture.svg"
if ! cmp "$tmp/picture.svg" picture.svg; then
  # last digits may differ with another numpy or scipy; the numbers themselves were asserted by example.py
  "$PYTHON" -B checks/samepicture.py "$tmp/picture.svg" picture.svg
fi
echo "Altered certificates and statements must be rejected"
run check_altered.py
echo "Tests at sampled points"
if [ "$mode" = full ]; then
  run sim.py; run check_matrix.py; run check_bif_conv.py; run check_bif.py; run bifg.py 3000 1; run bifg.py 3000 2
  run check_mono.py 1 400; run check_mono.py 2 400
  run check_range.py 1 3000; run check_range.py 2 3000; run check_range2.py 1 100; run check_range2.py 2 100
  run check_thm8.py 1 1500; run check_thm8.py 2 6000; run check_thm8_count.py 1 40; run check_thm8_count.py 2 150
  run check_thm9_alg.py; run check_thm9.py 1 1500; run check_thm9.py 2 4000; run check_thm9_count.py 1 60; run check_thm9_count.py 2 150
  run check_limit.py 1 25; run check_limit.py 2 25
else
  run sim.py; run check_bif_conv.py; run check_bif.py; run bifg.py 300 1
  run check_mono.py 1 150; run check_range.py 1 200; run check_range2.py 1 20
  run check_thm8.py 1 200; run check_thm8_count.py 1 4; run check_thm9_alg.py; run check_thm9.py 1 200; run check_thm9_count.py 1 4
  run check_limit.py 1 4
fi
echo "Errors planted in copies of the test programs must be caught"
if ! bash checks/planted.sh > "$tmp/planted" 2>&1; then cat "$tmp/planted"; echo "FAILED: planted.sh"; exit 1; fi
tail -n 1 "$tmp/planted"
if [ "$mode" = full ]; then
  echo "ALL CHECKS PASSED (full): $jobs program runs and 25 planted errors, $((SECONDS-start)) s"
else
  echo "ALL CHECKS PASSED (default): $jobs program runs and 25 planted errors, $((SECONDS-start)) s"
  echo "Skipped: check_matrix.py and the large samples; run 'bash verify.sh full' for them."
fi
echo "Not checked by any program: the hand-written steps of proof.md. The sampled tests are evidence, not proof."
