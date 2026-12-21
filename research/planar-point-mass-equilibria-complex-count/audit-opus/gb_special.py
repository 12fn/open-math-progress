import sys, json, itertools, sympy as sp
from gb_count import *
def count_explicit(C, M, prime=1000003):
    n=len(C); x,y=sp.symbols('x y'); S=sp.symbols('s1:%d'%(n+1))
    eqs=[S[i]**2*((x-C[i][0])**2+(y-C[i][1])**2)-1 for i in range(n)]
    eqs.append(x-sum(M[i]*(x-C[i][0])*S[i]**3 for i in range(n)))
    eqs.append(y-sum(M[i]*(y-C[i][1])*S[i]**3 for i in range(n)))
    gens=(x,y)+tuple(S)
    G=sp.groebner(eqs,*gens,order='grevlex',modulus=prime)
    lts=[sp.Poly(g,*gens).monoms(order='grevlex')[0] for g in G.exprs]
    nv=len(gens); pure={}
    for lt in lts:
        nz=[k for k in range(nv) if lt[k]>0]
        if len(nz)==1: pure[nz[0]]=min(pure.get(nz[0],10**9),lt[nz[0]])
    if len(pure)<nv: return 'NOT ZERO-DIM'
    return sum(1 for mon in itertools.product(*[range(pure[k]) for k in range(nv)]) if not any(all(mon[k]>=lt[k] for k in range(nv)) for lt in lts))
cases=json.loads(sys.argv[1])
for C,M in cases: print(C,M,count_explicit(C,M),flush=True)
