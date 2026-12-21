"""Produce four-ring certificates from face gluing, vertex deletion and Eq. (7)."""
import json, math
from functools import lru_cache
from fractions import Fraction as F

def chain(h, zig, curl=False):
    # build with cyclic lists and add across opposite or alternating off-opposite edges
    face = list(range(6))
    edges = list(zip(face,face[1:]+face[:1]))
    off=[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
    pos=off.copy()
    center=(0,0)
    n = 6
    for i in range(1,h):
        j = 1 if zig or i==1 else 2
        if curl and i==3: j=3
        u,v=pos[face[j]],pos[face[j+1]]
        center=tuple(x+y-z for x,y,z in zip(u,v,center))
        t=off.index((v[0]-center[0],v[1]-center[1]))
        for k in range(1,5):
            pos.append(tuple(x+y for x,y in zip(center,off[(t+(-1)**i*k)%6])))
        face = [face[j+1],n,n+1,n+2,n+3,face[j]]
        edges += list(zip(face,face[1:]))
        n += 4
    adj = [0]*n
    for x,y in edges:
        adj[x] |= 1<<y
        adj[y] |= 1<<x

    @lru_cache(None)
    def m(S):
        if not S: return 1
        k=S&-S
        T=S-k
        Y=adj[k.bit_length()-1]&T
        r=0
        while Y:
            r+=m(T-(Y&-Y))
            Y&=Y-1
        return r
    V=(1<<n)-1
    L=[[F(int(i==j)) + F(1,n) for i in range(n)] for j in range(n)]
    for x,y in edges:
        L[x][y]=L[y][x]=F(1,n)-F(m(V-(1<<x)-(1<<y)),m(V))
    R=[[F(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        d=L[i][i]
        L[i]=[v/d for v in L[i]]
        R[i]=[v/d for v in R[i]]
        for j in range(n):
            if i==j: continue
            f=L[j][i]
            L[j]=[x-f*y for x,y in zip(L[j],L[i])]
            R[j]=[x-f*y for x,y in zip(R[j],R[i])]
    k = n*(sum(R[i][i] for i in range(n))-1)
    order = sorted(range(n),key=pos.__getitem__)
    e = sorted([*sorted([order.index(i),order.index(j)]),m(V-(1<<i)-(1<<j))] for i,j in edges)
    g=order[-1]
    W=[[(R[i][j]-R[i][g]-R[g][j]+R[g][g])/m(V) for j in order[:-1]] for i in order[:-1]]
    D=math.lcm(*(x.denominator for row in W for x in row))
    return dict(value=[m(V),k.numerator,k.denominator],edges=e,D=D,B=[[int(x*D) for x in row] for row in W])

if __name__=='__main__':
    print(json.dumps(dict(linear=chain(4,False),zigzag=chain(4,True),bent=chain(4,True,True)),indent=1))
