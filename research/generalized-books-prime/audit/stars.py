# Referee check of cycle pendant stars: the construction of the text, checked as a complete labelling from the definition.
from math import gcd
import sys
sys.setrecursionlimit(20000)
def match(L,R):
    """bipartite matching L->R by coprimality (augmenting paths)"""
    to={}
    def aug(u,seen):
        for v in R:
            if v not in seen and gcd(u,v)==1:
                seen.add(v)
                if v not in to or aug(to[v],seen): to[v]=u;return True
        return False
    for u in L:
        if not aug(u,set()): return None
    return {u:v for v,u in to.items()}
def build(n,m):
    if m==0: return [2*i-1 for i in range(1,n+1)],[2*i for i in range(1,n+1)],[[] for _ in range(n)]
    if m==1: return [3*i-2 for i in range(1,n+1)],[3*i-1 for i in range(1,n+1)],[[3*i] for i in range(1,n+1)]
    O=list(range(1,2*n,2));C=list(range(2*n+1,4*n,2))
    pos=list(range(1,n+1,2))+[p for p in range(n,0,-1) if p%2==0]
    cyc=[C[p-1] for p in pos]
    layers=[list(range(2,2*n+1,2)),list(range(2*n+2,4*n+1,2))]+[list(range(j*n+1,(j+1)*n+1)) for j in range(4,m+2)]
    assert len(layers)==m and all(len(l)==n for l in layers)
    mc=match(O,C);assert mc
    inv={v:u for u,v in mc.items()};cen=[inv[c] for c in cyc]
    ms=[match(O,l) for l in layers];assert all(ms)
    return cyc,cen,[[q[z] for q in ms] for z in cen]
def verify(n,m,cyc,cen,lv):
    alll=cyc+cen+[x for l in lv for x in l]
    assert sorted(alll)==list(range(1,n*(m+2)+1)) and len(cyc)==len(cen)==len(lv)==n
    for i in range(n):
        assert gcd(cyc[i],cyc[(i+1)%n])==1 and gcd(cyc[i],cen[i])==1 and len(lv[i])==m
        assert all(gcd(cen[i],x)==1 for x in lv[i])
c=0
for n in range(3,41):
    for m in list(range(0,21))+[33,60]: verify(n,m,*build(n,m));c+=1
for n in (97,150,211): 
    for m in (0,1,2,3,9,16): verify(n,m,*build(n,m));c+=1
print('complete labellings verified:',c)
# Theorem 3 of Robertson and Small, both directions, brute force for small n and all a (any sign), b
bad=t=0
def pf(x): return [p for p in range(3,60,2) if x%p==0 and all(p%q for q in range(3,p,2))]
for n in range(1,9):
    for b in range(1,31):
        for a in range(-31,61):
            S=[a+k*b for k in range(n)]
            ex=match(list(range(1,2*n,2)),S) is not None
            crit=all(p>2*n-1 for p in pf(gcd(a,b)))
            bad+=ex!=crit;t+=1
print('Theorem 3 small cases',t,'mismatches',bad)
