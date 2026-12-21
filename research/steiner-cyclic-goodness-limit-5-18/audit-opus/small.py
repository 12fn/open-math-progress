# Exact L_c(v) by SAT. WLOG the ordering is 0..v-1 (relabel points by position).
# A triple is forbidden for k-goodness iff it fits in some window of k consecutive positions,
# i.e. its two smallest circular gaps a+b satisfy a+b+1<=k.
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def allowed(v,k,x,y,z):
    g=sorted([y-x,z-y,v-z+x]); return g[0]+g[1]+1>k
def window_ok(v,k,blocks):
    for s in range(v):
        W={(s+i)%v for i in range(k)}
        if any(set(b)<=W for b in blocks): return False
    return True
def solve(v,k,timeout=None):
    pool=IDPool(); T=[tr for tr in itertools.combinations(range(v),3) if allowed(v,k,*tr)]
    var={tr:pool.id(tr) for tr in T}
    by={p:[] for p in itertools.combinations(range(v),2)}
    for tr in T:
        for p in itertools.combinations(tr,2): by[p].append(var[tr])
    s=Cadical153()
    for p,lits in by.items():
        if not lits: return False,None
        enc=CardEnc.equals(lits=lits,bound=1,vpool=pool,encoding=EncType.seqcounter)
        for c in enc.clauses: s.add_clause(c)
    ok=s.solve()
    if not ok: return False,None
    m=set(l for l in s.get_model() if l>0)
    blocks=[tr for tr in T if var[tr] in m]
    # independent verification
    cov={}
    for b in blocks:
        for p in itertools.combinations(b,2): cov[p]=cov.get(p,0)+1
    assert len(cov)==v*(v-1)//2 and set(cov.values())=={1}
    assert window_ok(v,k,blocks)
    return True,blocks
if __name__=="__main__":
  for v in map(int,sys.argv[1:]):
     U=(5*v+19)//18; best=None
     k=2
     while True:
         t0=time.time(); ok,_=solve(v,k+1)
         print(f'  v={v} k={k+1}: {"SAT" if ok else "UNSAT"} ({time.time()-t0:.1f}s)',flush=True)
         if not ok: break
         k+=1
     print(f'v={v}: L_c={k}  U(v)={U}  U-2={U-2}',flush=True)
