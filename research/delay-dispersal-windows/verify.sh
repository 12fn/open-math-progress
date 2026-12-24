#!/usr/bin/env bash
# Checks for this page.  No network.  One job at a time.
#   bash verify.sh        the main checks and the altered statements that must be rejected (about 1 minute)
#   bash verify.sh full   also the simulation of the full model and one short run of the search behind CONJECTURES.md (about 3 minutes in all)
# Needs Python 3 with numpy, sympy and mpmath (another Python: PYTHON=...).
# Exit codes: 0 all passed, 1 a check failed, 64 unknown argument, 77 a needed tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LC_ALL=C.UTF-8
PY=${PYTHON:-python3}

if [ $# -gt 1 ]; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
case "${1-main}" in
  main) MODE=main ;;
  full) MODE=full ;;
  *) echo "unknown argument: $1 (usage: bash verify.sh [full])" >&2; exit 64 ;;
esac
if ! command -v "$PY" >/dev/null 2>&1; then echo "NOT RUN: Python 3 is missing ($PY). Set PYTHON to a Python 3." >&2; exit 77; fi
for p in numpy sympy mpmath; do
  if ! "$PY" -c "import $p" 2>/dev/null; then echo "NOT RUN: this Python has no $p (pip install $p), or set PYTHON. checks/certify.py and checks/certify2.py need no package." >&2; exit 77; fi
done

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
trap 'echo "FAILED (line $LINENO)" >&2' ERR
OUT=$T/out

step() { echo; echo "[$SECONDS s] $*"; }
fail() { echo "FAILED: $*" >&2; exit 1; }
# ok CMD...: must end with exit code 0 and print no nan.  The last line of its output is shown.
ok() { local rc=0; "$@" >"$OUT" 2>&1 || rc=$?
  if [ $rc -ne 0 ]; then tail -5 "$OUT" >&2; fail "exit code $rc from: ${*:2}"; fi
  if grep -qiwE 'nan|inf' "$OUT"; then fail "nan or inf in the output of: ${*:2}"; fi
  tail -1 "$OUT" | cut -c1-200; }
# has TEXT: the last output must contain TEXT
has() { grep -qF -- "$1" "$OUT" || { tail -5 "$OUT" >&2; fail "expected in the output: $1"; }; }
# rejects PATTERN CMD...: must end with a nonzero exit code AND say why
rejects() { local pat=$1 rc=0; shift; "$@" >"$OUT" 2>&1 || rc=$?
  [ $rc -ne 0 ] || fail "altered statement was accepted: ${*:2}"
  grep -qE -- "$pat" "$OUT" || { tail -5 "$OUT" >&2; fail "stopped for another reason: ${*:2}"; }
  grep -E -- "$pat" "$OUT" | head -1 | cut -c1-190; }

step "the nine examples in exact arithmetic, two programs"
ok "$PY" checks/certify.py
has "ALL CERTIFIED"
ok "$PY" checks/certify2.py
has "ALL NINE EXAMPLES CERTIFIED"
step "sizes and critical delays, against the list behind the table in README.md"
ok "$PY" checks/check_sizes.py
has "ALL SIZES AGREE WITH THE LIST BEHIND README.md"
step "the eigenvalue against formula (19) as printed"
ok "$PY" checks/check_formula19.py
has "ALL OK"
step "identities of proof.md, symbolic"
ok "$PY" checks/check_algebra.py
has "ALL OK"
step "construction of Theorem 5 for n = 3, 4, 5"
ok "$PY" checks/check_hierarchy.py
has "ALL OK"
step "random tests of Theorems 1, 2, 4 and Proposition 1, straight from the definition"
ok "$PY" checks/check_theorems.py
has "ALL OK"

step "altered statements that must be rejected"
rejects "^REJECTED: ratio 2 with d=0.106" "$PY" checks/certify.py --altered dispersal
rejects "^REJECTED: ratio 1000 with d=0: S must have positive" "$PY" checks/certify.py --altered reducible
rejects "^REJECTED: 4 with d=0.106" "$PY" checks/certify2.py --altered dispersal
rejects "^REJECTED" "$PY" checks/check_theorems.py --altered theorem1
rejects "^REJECTED" "$PY" checks/check_theorems.py --altered theorem2
rejects "^REJECTED" "$PY" checks/check_theorems.py --altered theorem4-low
rejects "^REJECTED" "$PY" checks/check_theorems.py --altered theorem4-high
rejects "^REJECTED" "$PY" checks/check_hierarchy.py --altered edge
sed 's/t=t\*(-x)\/k/t=t*(-x)\/(k+1)/' checks/certify.py > "$T/certify.py"
if cmp -s checks/certify.py "$T/certify.py"; then fail "the wrong series was not planted"; fi
rejects "^REJECTED: self-test" "$PY" "$T/certify.py"
plant2() { sed "$1" checks/certify2.py > "$T/certify2.py"
  if cmp -s checks/certify2.py "$T/certify2.py"; then fail "the error was not planted in certify2.py: $1"; fi
  rejects "^REJECTED: self-test" "$PY" "$T/certify2.py"; }
plant2 's/lo = min(sum(S/lo = max(sum(S/'
plant2 's/return ONE \* ONE \/\/ hi, -(-ONE \* ONE \/\/ lo)/a, b = ONE * ONE \/\/ hi, -(-ONE * ONE \/\/ lo); return a + a \/\/ 10**12, b + b \/\/ 10**12/'
for f in checks/*.py; do rejects "refusing to run under -O" "$PY" -O "$f" >/dev/null; done
echo "python -O is refused by every program"
for f in checks/*.py; do
  rc=0; "$PY" "$f" no-such-argument >/dev/null 2>&1 || rc=$?
  [ $rc -eq 64 ] || fail "unknown argument: exit code $rc from $f"
done
echo "unknown arguments are refused by every program"

if [ $MODE = main ]; then
  echo
  echo "Not run here (bash verify.sh full): simulate.py and limit_climb.py (floating point; no proof uses them)."
else
  step "the full consumer-resource model"
  ok "$PY" checks/simulate.py
  has "ALL OK"
  step "the search behind CONJECTURES.md, one restart for n = 4"
  ok "$PY" checks/limit_climb.py 4 1 1
  has "three windows found for n = 4"
fi

echo
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
