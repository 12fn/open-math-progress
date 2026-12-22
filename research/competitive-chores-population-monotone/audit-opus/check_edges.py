"""Ties / grid hits, distinct prices -> distinct profiles, parity, odd-count failures; random exact."""
import random
from solver import *
random.seed(5)
from collections import Counter
# paper's 2x2 example and hand cases
for rows in ([(1,2),(3,1)],[(1,1),(1,1)],[(1,1),(1,2)],[(1,3),(1,1),(3,1)],[(1,2),(1,2),(5,1)]):
    r=[(F(a),F(b)) for a,b in rows]; e=equilibria(r); print(rows,'count',len(e),'prices',sorted(str(p) for v in e.values() for p in v))
par=Counter()
for n in range(1,6):
    for _ in range(400):
        r=[(F(random.randint(1,6)),F(random.randint(1,6))) for _ in range(n)]
        e=equilibria(r); assert e
        ps=[p for v in e.values() for p in v]
        assert all(len(v)==1 for v in e.values()) and len(set(ps))==len(ps)
        U=[a/(a+b) for a,b in r]
        # statement (1)
        T=sorted(t for t in {n*u for u in U}|{F(k) for k in range(1,n)} if sum(n*u<t for u in U)<=t<=sum(n*u<=t for u in U))
        assert T==sorted(ps),(r,T,ps)
        generic=len(set(U))==n and not any((n*u).denominator==1 for u in U)
        S=[sum(n*u<=k for u in U) for k in range(n+1)]; J=sum(S[k]==k for k in range(1,n+1))
        if generic: assert len(e)==2*J-1
        else: par[len(e)%2]+=1
print('non-generic parity of count (even counts occur, so genericity is needed):',dict(par)); print('PASS')
