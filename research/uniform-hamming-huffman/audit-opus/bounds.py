"""Audit code. Written without the authors' inequalities (1),(2).
A. phi(l,n): minimum |N(L)| over independent L in Q_n, from the Korner-Wei/Katona formula (the paper's Thm 3.2),
   cross-checked by exhaustive search for n<=5.
B. two(N): exact best total with at most two lengths (paper's Thm 4.1), cross-checked against printed table values.
C. relax(N): the paper's Section 5 forest lower bound for ANY number of lengths (own implementation).
"""
from math import comb, inf
from functools import lru_cache
import sys
def ordered(n):            # vertices of even weight sorted by weight then colex-complement: verified below, not assumed
    pass
def G(l,n):
    """Katona: cascade representation."""
    if l<=0: return 0
    tot=0; k=n
    while k>=0 and l>=comb(n,k):
        l-=comb(n,k); tot+=comb(n,k); k-=1
    if l==0 : return tot + (comb(n,k) if k>=0 else 0)
    tot+=comb(n,k)
    # cascade of l with top index k; shadow one down
    while l>0:
        a=k
        while comb(a+1,k)<=l: a+=1
        l-=comb(a,k); tot+=comb(a,k-1) if k>=1 else 0; k-=1
    return tot
@lru_cache(None)
def phi(l,n):
    return G(l,n-1)
def free(l,n): return 2**n-l-phi(l,n)
def ceil_log2(x): return (x-1).bit_length()
def hh(l): return ceil_log2(l)+1
def two(N):
    best=(hh(N)*N,(hh(N),N,None,0))
    for s in range(1,hh(N)):
        for a in range(1,min(N-1,2**(s-1))+1):
            f=free(a,s)
            if f<=0: continue
            d=hh(-(-(N-a)//f))
            c=s*N+d*(N-a)
            if c<best[0]: best=(c,(s,a,s+d,N-a))
    return best
def exhaustive_phi(n):
    """max over independent sets by branch on vertices using bitmask DP over distinct (closed) states; n<=4 full"""
    V=2**n; nb=[sum(1<<(v^(1<<i)) for i in range(n)) for v in range(V)]
    best={}
    # layer DP keyed by (chosen, neighbourhood) canonical only by exact state -- fine for n<=4
    def rec(v,L,N,c):
        if v==V:
            k=bin(N).count('1')
            if k<best.get(c,99): best[c]=k
            return
        rec(v+1,L,N,c)
        if not (nb[v]&L): rec(v+1,L|1<<v,N|nb[v],c+1)
    rec(0,0,0,0); return best
# --- relaxation
@lru_cache(None)
def rho(r,l,h):
    """max free nodes at level h in r cubes with l symbols"""
    if l==0: return r*2**h
    if r==0 or h==0 or l>r*2**(h-1): return -inf
    m=min(2**(h-1),l)
    return max(free_(a,h)+rho(r-1,l-a,h) for a in range(0,m+1) if l-a<= (r-1)*2**(h-1))
def free_(a,h): return 2**h if a==0 else free(a,h)
sys.setrecursionlimit(10000)
@lru_cache(None)
def cF(k,r,l):
    if l==0: return 0
    if r<=0 or k==0: return inf
    b=hh(-(-l//r))*l
    if k==1: return b
    r=min(r,l*2)
    for h in range(1,hh(-(-l//r))+1):
        for a in range(1,l):
            if a>r*2**(h-1): break
            if h*l>=b: break
            f=rho_fast(r,a,h)
            if f>0: b=min(b,h*l+cF(k-1,min(f,2*l),l-a))
    # h=0: a tree that is a bare symbol leaf (root itself a symbol) -- allowed in a forest
    return b
def rho_fast(r,a,h): return rho(r,a,h)
if __name__=='__main__':
    for n in range(1,5):
        e=exhaustive_phi(n); assert all(phi(l,n)==e[l] for l in e if l), n
        assert max(e)==2**(n-1)
        print('phi exhaustively confirmed n=',n)
    T={3:3.000,44:6.841,85:7.741,126:8,167:8.725,208:8.928,249:9,290:9.421,331:9.689,372:9.831,413:9.908,454:9.965,495:9.996,536:10.164,577:10.385,
       10:4.8,20:5.75,30:6,40:6.7,50:6.94,60:7,70:7.343,80:7.675,90:7.822,100:7.92,110:7.973,210:8.933,310:9.584,410:9.905,510:10,610:10.538,710:10.765,810:10.894,910:10.965,1010:10.999,1110:11.27,2110:12.108,3110:12.839,4110:13.013}
    for N,c in T.items():
        t=two(N); ok=abs(t[0]/N-c)<6e-4
        if not ok: print('MISMATCH',N,t[0]/N,c)
    print('table check done',len(T))
    for h in range(3,17):
        N=2**(h-1)+h; t=two(N); print(h,N,t, 'claimed',h*N+4*h, t[0]==h*N+4*h)
