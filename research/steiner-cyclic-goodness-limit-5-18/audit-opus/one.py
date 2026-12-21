import sys, itertools, time
from pysat.solvers import Cadical153
from small import allowed, window_ok
v,k=map(int,sys.argv[1:3])
T=[tr for tr in itertools.combinations(range(v),3) if allowed(v,k,*tr)]
var={tr:i+1 for i,tr in enumerate(T)}
by={p:[] for p in itertools.combinations(range(v),2)}
for tr in T:
    for p in itertools.combinations(tr,2): by[p].append(var[tr])
s=Cadical153(); t0=time.time(); empty=False
for p,l in by.items():
    if not l: empty=True
    s.add_clause(l)
    for a,b in itertools.combinations(l,2): s.add_clause([-a,-b])
# symmetry: reflection x -> 1-x fixes pair {0,1}; its block {0,1,z} maps to {1,0,1-z}. Require z <= 1-z mod v, i.e. z in [2,(v+1)//2]
zs=[var[tr] for tr in T if tr[0]==0 and tr[1]==1 and tr[2]<=(v+1)//2]
s.add_clause(zs)
ok=False if empty else s.solve()
if ok:
    m=set(x for x in s.get_model() if x>0); blocks=[tr for tr in T if var[tr] in m]
    cov={}
    for b in blocks:
        for p in itertools.combinations(b,2): cov[p]=cov.get(p,0)+1
    assert len(cov)==v*(v-1)//2 and set(cov.values())=={1} and window_ok(v,k,blocks)
print(f'v={v} k={k}: {"SAT" if ok else "UNSAT"} {time.time()-t0:.1f}s',flush=True)
