#!/bin/bash
# Puts one error at a time into a temporary copy of a program and shows that the run then stops with an AssertionError.
# usage: bash planted.sh        exit code 0 only if every error was planted and caught
set -u
cd "$(dirname "$0")"; PY=${PYTHON:-python3}; bad=0; tot=0
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-2} PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1
TMP=$(mktemp -d) || exit 1; trap 'rm -rf -- "$TMP"' EXIT
t(){ # name file args sed-script
  local f="$TMP/x_$1.py"; sed "$4" "$2" > "$f"; tot=$((tot+1))
  if cmp -s "$2" "$f"; then echo "$1 : NOT PLANTED"; bad=$((bad+1)); return; fi
  local o c l; o=$(bash run.sh timeout 900 "$PY" -B "$f" $3 2>&1); c=$?
  l=$(printf '%s\n' "$o" | tail -n 1 | cut -c1-170)
  if [ "$c" -eq 1 ] && printf '%s\n' "$l" | grep -q "^AssertionError"; then echo "$1 : $2 $3 : caught : $l"
  else echo "$1 : $2 $3 : NOT CAUGHT (exit $c) : $l"; bad=$((bad+1)); fi
}
for v in 8 9; do F=check_thm${v}_count.py
 t c${v}_weight $F "1 3" 's/x\[2\]\*(s\*n\*p/x[2]*(s*m*p/'
 t c${v}_wrongF $F "1 3" 's/F=(s+1)\/(s+1+r)/F=(s+2)\/(s+2+r)/'
 t c${v}_half   $F "1 3" 's/for C in Cs:/for C in Cs[::2]:/'
 t c${v}_nan    $F "1 3" 's/^        Y=onray(C)$/        Y=onray(C) if len(val)%3 else None/'
 t c${v}_nocross $F "1 3" 's/cr=\[q for q in .*$/cr=[]/'
done
t t8_nocomplex check_thm8.py "1 200" 's/if om2>1e-9\*S\*S:/if om2>1e99:/'
t t8_noQgek    check_thm8.py "1 200" 's/^def run(r,s,b,Q,k,al):/&\n    if Q>=k: return/'
t t8_allskip   check_thm8.py "1 200" 's/if H<1e-5\*/if H<1e5*/'
t t8_eta       check_thm8.py "1 200" 's/\[1,0,0,-(s+k)\]\],float)/[1,0,0,-(s+1+k)]],float)/'
t t9_th        check_thm9.py "1 80" 's/R=r-Q;th=al\*R\/r;sc=/R=r-Q;th=al;sc=/'
t t9_eta       check_thm9.py "1 80" 's/\[1,0,0,-(s+k)\]\],float)/[1,0,0,-(s+1+k)]],float)/'
t t9_lam       check_thm9.py "1 80" 's/lam=-xd/lam=xd/'
t t9_rhs0      check_thm9.py "1 80" 's/rhs=P1\*(k-h)\/v+(k-r-b+h)\*\*2\/4/rhs=0*v/'
t t9_z         check_thm9.py "1 80" 's/;z=v-vd;/;z=np.where(Q>=k,-1,1)*(v-vd);/'
t t9_hconst    check_thm9.py "1 80" 's/^    wt=np.gradient/    if Q>=k: h=0*h+H\n&/'
t t9_allskip   check_thm9.py "1 80" 's/if H<1e-6\*sc/if H<1e6*sc/'
t li_nocurve   check_limit.py "1 3" 's/return np.where(ok&~big,Y,np.nan)/return np.nan*Y/'
t li_nocross   check_limit.py "1 3" 's/cr=np.nonzero(v\[:-1\]\*v\[1:\]<0)\[0\]/cr=np.nonzero(v[:-1]*v[1:]<0)[0][:0]/'
t li_half      check_limit.py "1 3" 's/Y=curve(r,s,kap,inf,Cs);/&Y[::2]=np.nan;/'
t li_wrongF    check_limit.py "1 3" 's/;F=(s+1)\/(s+1+r);/;F=(s+2)\/(s+2+r);/'
echo "planted $tot, not caught or not planted $bad"
[ "$tot" -eq 25 ] && [ "$bad" -eq 0 ]
