import sys; from math import comb
from collections import defaultdict
src=open('check.py').read(); ns={}
exec('from collections import defaultdict\n'+src[src.index('def rec(k,N)'):src.index('R={}')],ns); rec=ns['rec']
def pm(a,b,N):
    c=defaultdict(int)
    for (i,x),u in a.items():
        for (j,y),v in b.items():
            if i+j<=N:c[i+j,x+y]+=u*v
    return c
N=16
F={(n,i):c for n,r in enumerate(rec(1,N)) for i,c in enumerate(r) if c}
G=pm({(1,0):1,(2,1):1,(2,0):-1},pm(F,F,N),N);G[0,0]+=1
print('F_1 = 1+z(1+(q-1)z)F_1^2, n<=16:',{k:v for k,v in G.items() if v}==F)
print('F_2 at q=0 is binom(n,floor(n/2)), n<=16:',[r[0] for r in rec(2,N)]==[comb(n,n//2) for n in range(N+1)])
