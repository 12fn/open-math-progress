#!/usr/bin/env bash
# Checks for this page. No network. One job at a time.
#   bash verify.sh        the exact checks and the altered statements that must be rejected (about half a minute)
#   bash verify.sh full   also the first referee's test of 250 random rings (about one more minute)
#   bash verify.sh lean   the same as the first line, then the Lean files (one more minute, about 5 GB of memory)
# Needs Python 3 with mpmath (another Python: PYTHON=...). Lean also runs if FC names a project with a built Mathlib.
# Exit codes: 0 all passed, 1 a check failed, 64 unknown argument, 77 a needed tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 LC_ALL=C.UTF-8
PY=${PYTHON:-python3}

usage="usage: bash verify.sh [full|lean]"
if [ $# -gt 1 ]; then echo "$usage" >&2; exit 64; fi
case "${1-main}" in
  main|full|lean) MODE=${1-main} ;;
  *) echo "unknown argument: $1 ($usage)" >&2; exit 64 ;;
esac
if ! command -v "$PY" > /dev/null 2>&1; then echo "NOT RUN: Python 3 is missing ($PY). Set PYTHON to a Python 3." >&2; exit 77; fi
if ! "$PY" -c 'import mpmath' 2> /dev/null; then echo "NOT RUN: this Python has no mpmath (pip install mpmath), or set PYTHON." >&2; exit 77; fi

T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "FAILED (line $LINENO)" >&2' ERR
OUT=$T/out

step() { echo; echo "[$SECONDS s] $*"; }
fail() { echo "FAILED: $*" >&2; exit 1; }
# ok PROGRAM LOG: must end with exit code 0 and print exactly the published log. The last line is shown.
ok() { local rc=0; "$PY" "$1" > "$OUT" 2>&1 || rc=$?
  if [ $rc -ne 0 ]; then tail -5 "$OUT" >&2; fail "exit code $rc from $1"; fi
  if ! cmp -s "$OUT" "$2"; then diff "$OUT" "$2" >&2 || true; fail "the output of $1 differs from $2"; fi
  tail -1 "$OUT" | cut -c1-200; }
# rejects MESSAGE FILE SED WHAT: the altered copy of FILE must stop, with MESSAGE as the last line of its output
rejects() { local rc=0
  mkdir -p "$T/copy"; cp audit/own.py audit/ext_h.py "$T/copy/"
  sed "$3" "$2" > "$T/copy/altered.py"
  if cmp -s "$2" "$T/copy/altered.py"; then fail "nothing was altered: $4"; fi
  "$PY" "$T/copy/altered.py" > "$OUT" 2>&1 || rc=$?
  [ $rc -ne 0 ] || fail "altered statement was accepted: $4"
  tail -1 "$OUT" | grep -qF -- "AssertionError: $1" || { tail -3 "$OUT" >&2; fail "stopped for another reason: $4"; }
  echo "rejected: $4 -- $1"; }

step "examples, family for n = 5 to 19, formula and exact bad set (checks/check.py)"
ok checks/check.py checks/check.log
step "search for small examples (checks/find.py)"
ok checks/find.py checks/find.log
step "statements of extension.md and numbers of the README (checks/second_check.py)"
ok checks/second_check.py checks/second_check.log
step "the first referee's programs (audit/ext4.py, audit/fam.py)"
ok audit/ext4.py audit/ext4.log
ok audit/fam.py audit/fam.log

step "altered statements that must be rejected"
C=checks/check.py; S=checks/second_check.py; E=audit/ext4.py
rejects "D_{2n-1} is not positive" $C '/^c,D,u,lo=counterexample/s/unit(5,2,0,6)/unit(5,2,0,5)/' "five genes with Hill coefficient 5 instead of 6"
rejects "not a steady state (mRNA)" $C 's/al=F(4\*n\*n+49,/al=F(4*n*n+50,/' "50 instead of 49 in alpha"
rejects "formula" $C 's/mp.fprod(x+(-1)\*\*l\*k/mp.fprod(x-(-1)**l*k/' "the opposite sign of K in formula (1)"
rejects "Proposition C, sign word" $S 's/^def gene7(h): return F(h,2)/def gene7(h): return F(7 if h==10 else h,2)/' "Proposition C with Hill coefficient 7 instead of 10"
rejects "Lemma B, sign word" $S 's/r.append(b); K\*=b;/r.append(b);/' "Lemma B without the factor b in K"
rejects "Proposition A" $S 's/for s in (1,-1))/for s in (-1,1))/' "Proposition A just below R_1 instead of above"
rejects "D_{n+1}" $S 's/D\[n\]==D0\[n\]+K\*M/D[n]==D0[n]-K*M/' "Proposition D with the opposite sign of M"
rejects "sign word for n=7" $E 's/K=F(h,2)\*\*7/K=F(7 if h==10 else h,2)**7/' "referee's program: Hill coefficient 7 instead of 10"
rejects "Lemma B: no fast rate found" $E 's/a=a+\[b\]; K\*=b;/a=a+[b];/' "referee's program: K without the factor b"

if [ "$MODE" = full ]; then
  step "the first referee's test of 250 random rings with nonlinear laws (audit/own.py)"
  ok audit/own.py audit/own.log
else
  echo; echo "Not run here: audit/own.py, about one minute (bash verify.sh full)."
fi

if [ "$MODE" = lean ] || [ -n "${FC:-}" ]; then
  step "Lean (lean/run.sh)"
  rc=0; bash lean/run.sh || rc=$?
  if [ $rc -eq 77 ]; then echo "The checks above passed. The Lean files were NOT checked: Lean or Mathlib is missing, see the line above." >&2; exit 77; fi
  [ $rc -eq 0 ] || fail "lean/run.sh ended with exit code $rc"
else
  echo "Not run here: the Lean files (bash verify.sh lean, or set FC to a project with a built Mathlib)."
fi

echo
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
