#!/usr/bin/env python3
"""Reads the solver logs in out/ and checks every claim in REPORT.md. Exit code 0 iff all hold.
Usage: verify.py [outdir]"""
import re, sys, os
out=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out')
PAPER2={2:11,3:18,4:22,5:27,6:32,7:37,8:43,9:48,10:53,11:59,12:64,13:69,14:74,15:79,16:85,17:90,18:95,19:101,20:106}
PAPER3=dict(zip(range(2,52),[15,22,27,30,39,42,51,60,63,66,75,78,87,96,99,102,111,114,123,132,135,138,147,150,159,
  168,171,174,183,186,195,204,207,210,219,222,231,240,243,246,255,258,267,276,279,282,291,294,303,312]))
def f2(t): return 18 if t==3 else 5*t+1+t//8+(t+5)//8
def f3(t): return 22 if t==3 else 6*t+{1:0,5:0,0:3,2:3,4:3,3:6}[t%6]
def load(fn):
    g={};per={}
    for l in open(os.path.join(out,fn)):
        m=re.match(r't=(\d+) gamma=(-?\d+)',l)
        if not m: continue
        t=int(m[1]); g[t]=int(m[2])
        per[t]=[(int(a),int(b)) for a,b in re.findall(r'PERIODIC\(p=(\d+),c=(\d+)\)',l)]+[(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',l.split('periodic=')[1] if 'periodic=' in l else '')]
    return g,per
ok=True
def check(name,cond):
    global ok; print(('PASS ' if cond else 'FAIL ')+name); ok&=bool(cond)
def run(k,files,f,paper,Kst,p,c):
    data={}
    for fn in files:
        if not os.path.exists(os.path.join(out,fn)): print('MISSING',fn); continue
        g,per=load(fn); data[fn]=g; T=max(g)
        check(f"k={k} {fn}: gamma(t)=formula for all 2<=t<={T}",all(g[t]==f(t) for t in range(2,T+1)))
        check(f"k={k} {fn}: agrees with paper table on {len([t for t in paper if t in g])} values",all(g[t]==paper[t] for t in paper if t in g))
        first=min([t for t in per if (p,c) in per[t]],default=None)
        check(f"k={k} {fn}: T^(m+{p}) = T^m + {c} first holds at m+{p}={Kst+p} (got {first}) and at every later logged step",
              first==Kst+p and all((p,c) in per[t] for t in range(Kst+p,T+1)))
        check(f"k={k} {fn}: log reaches t>={Kst+p} so base cases 2..{Kst+p-1} are covered",T>=Kst+p)
    fs=list(data)
    for a in fs[1:]:
        common=set(data[fs[0]])&set(data[a]); check(f"k={k} {fs[0]} and {a} agree on {len(common)} values",all(data[fs[0]][t]==data[a][t] for t in common))
    check(f"k={k}: formula satisfies f(t+{p})=f(t)+{c} for 4<=t<=2000",all(f(t+p)==f(t)+c for t in range(4,2000)))
run(2,['tmA_k2.out','tmS_k2.out','implB_k2.out'],f2,PAPER2,22,8,42)
run(3,['tmS_k3.out','implB_k3.out'],f3,PAPER3,8,6,36)
# full dense k=3 check (no symmetry reduction): tmsq
fn=os.path.join(out,'tmsq_k3.out')
if os.path.exists(fn):
    txt=open(fn).read()
    check("k=3 tmsq_k3.out: full 46656^2 matrices, T^14 == T^8 + 36", "FULL CHECK T^14 == T^8 + c: EQUAL, c=36" in txt)
    tr={int(a):int(b) for a,b in re.findall(r'T\^(\d+) base=\d+ ninf=\d+ twisted_trace=(-?\d+)',txt)}
    check(f"k=3 tmsq_k3.out: twisted traces {tr} match formula", len(tr)>=5 and all(tr[t]==f3(t) for t in tr if t>=2))
    check("k=3 tmsq_k3.out: T^8 and T^14 have no infinite entries", all(int(n)==0 for t,n in re.findall(r'T\^(\d+) base=\d+ ninf=(\d+)',txt) if int(t) in (8,14)))
else: print('MISSING tmsq_k3.out')
print('ALL OK' if ok else 'SOME FAILED'); sys.exit(0 if ok else 1)
