import sys,time
from cs import *
K=int(sys.argv[1]); tl=float(sys.argv[2])
N=2**(K+1)-1
row=[]
for c in range(1,N+1):
    root=2**c
    V=subtree(root,K)
    # numeric feasibility
    feas=any(g*c<=N<=g*(c+K) for g in range(1,N+1))
    if not feas: row.append('.'); continue
    r=solve(V,{1:N},None,tl)
    if r is None: row.append('N')
    elif r=='UNK': row.append('?')
    else:
        fin=replay(set(V),r,extern=[1]); assert fin=={1:N}
        row.append('Y')
print(K,''.join(row),flush=True)
