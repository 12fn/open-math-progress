"""Exact Euclidean all-vertex comparisons for single trees outside the main family, including n0>n1.
Standard library only.  A tree is a list of neighbourhoods (subsets of P0) of the P1 vertices."""
from fractions import Fraction as Q
from exact_family import sq,P
def H(n0,n1):
    nb=[[0] for _ in range(n1)]
    for i in range(1,n0): nb[(i-1)%n1].append(i)
    return nb
def F(n0,n1,e):
    """root ~ w_1..w_{n1-1}; u_1 ~ w_1,w_n1; e leaves on w_n1; remaining leaves evenly on w_1..w_{n1-1},
    with w_1 (which also carries u_1) getting a minimum load of them"""
    nb=[[0] for _ in range(n1-1)]+[[]];nb[0].append(1);nb[-1]=[1]+list(range(2,2+e))
    load=[1]+[0]*(n1-2)
    for i in range(2+e,n0):
        j=min(range(n1-1),key=lambda t:(load[t],t));load[j]+=1;nb[j].append(i)
    return nb
def score(nb,n0):
    N=n0+len(nb);adj=[[] for _ in range(N)]
    for j,s in enumerate(nb):
        for i in s:adj[i].append(n0+j);adj[n0+j].append(i)
    par=[None]*N;order=[0]
    for v in order:
        for w in adj[v]:
            if w!=par[v]: par[w]=v;order.append(w)
    assert sorted(order)==list(range(N)) and sum(map(len,nb))==N-1
    kids=[[w for w in adj[v] if w!=par[v]] for v in range(N)]
    def run(r):
        t=[0]*N
        for v in reversed(order):
            den=r-sum(t[w] for w in kids[v])
            if v==0: res=den
            elif den<=0: return None
            else: t[v]=1/den
        x=[Q(1)]*N
        for v in order[1:]: x[v]=x[par[v]]*t[v]
        return res,x
    lo,hi=0,N            # lambda in units; residual at lo is None (too small) or negative
    lo*=10**12;hi*=10**12
    while hi-lo>1:
        m=(lo+hi)//2;z=run(Q(m,10**12))
        if z is None or z[0]<=0: lo=m
        else: hi=m
    a,b=run(Q(lo,10**12)),run(Q(hi,10**12));assert a[0]<=0<b[0]
    up,dn=a[1],b[1]      # entries decrease in lambda; positive throughout the bracket
    nums = (N-sum(up), N-sum(dn))
    dens = (sq(sum(u*u for u in dn), 0), sq(sum(u*u for u in up), 1))
    assert dens[0] > 0
    vals = [x/d for x in nums for d in dens]   # all four corners: some trial trees have negative scores
    return min(vals), max(vals)
if __name__=="__main__":
    print("check (3,7):",*(float(x) for x in score(F(3,7,1),3)),*(float(x) for x in score(H(3,7),3)))
    for n0,n1 in ((5,7),(6,7),(7,7),(9,7),(10,7),(14,8),(20,8),(26,9),(60,54)):
        h=score(H(n0,n1),n0);best=None
        for e in range(0,min(n0-1,8)):
            t=score(F(n0,n1,e),n0)
            if best is None or t[0]>best[0][0]: best=(t,e)
        assert best[0][0]>h[1]
        print((n0,n1),"tree F with e =",best[1],"score",round(float(best[0][0]),8),"> H",round(float(h[1]),8))
