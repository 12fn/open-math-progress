"""Independent consistency tests of the parity-switch formula in proof.md."""
from itertools import combinations, product, permutations
from random import Random
from math import prod
from certify import mix

def cross_check(R,rng):
    V=list(range(len(R)))
    n=len(V)
    # Integer differences from the reference, prior to gauge change.
    def u(a,b,c):
        return int(R[a].index(b)<R[a].index(c))-int(b<c)
    def k(a,b,c):
        return u(a,b,c)-u(b,a,c)-u(c,a,b)
    def ori(a,b,c,d):
        # Determine cyclic order by inversion parity.
        return prod(1 if R[a].index(i)<R[a].index(j) else -1 for i,j in combinations([b,c,d],2))
    def quad(a,b,c,d):
        return (ori(a,b,c,d),-ori(b,a,c,d),ori(c,a,b,d),-ori(d,a,b,c))
    Qs=list(combinations(V,4))
    Ts=list(combinations(V,3))
    def odd(T):return abs(sum(quad(*T)))==2
    for r in V:
        rule=rng.choices(range(4),weights=mix)[0]
        edges={(a,b):rng.choice([-1,1]) for a,b in combinations(V,2)}
        def w(a,b,c):
            if r in (a,b,c):return 0
            A=quad(a,b,c,r)
            m=sum(A)//2
            if abs(m)!=1:return 0
            t=A.index(-m)
            if rule==1 or rule==2 and t in (2,3) or rule==3 and t==2:
                return m if t<2 else -m
            return edges[a,b] if a<b else -edges[b,a]
        def h(a,b):
            # Gauge at vertex 0, independent of the root r.
            return (k(0,a,b)+w(0,a,b))%2 if 0<a<b else 0
        def x(a,b,c):
            def new(i,j,l):return u(i,j,l)+h(i,j)-h(i,l)
            z=new(a,b,c)-new(b,a,c)-new(c,a,b)+w(a,b,c)
            assert z%2==0
            return z//2%2
        switches=[]
        for a,b,c in Ts:
            for i,j,l in [(a,b,c),(b,c,a),(c,a,b)]:
                assert x(i,j,l)==x(j,i,l)
                if x(i,j,l):switches.append(({i,j},l))
        actual=0
        for Q in Qs:
            i,j,l,t=Q
            assert odd(Q)==(sum(w(*T)!=0 for T in combinations(Q,3))%2==1)
            for a,b,c,d in [(i,j,l,t),(i,l,j,t),(i,t,j,l)]:
                e,f={a,b},{c,d}
                bit=int(b==l)
                for edge,z in switches:
                    if (edge==e and z in f) or (edge==f and z in e):bit^=1
                A,B,C,D=quad(a,b,c,d)
                L=A+B-C-D+2*(w(a,b,c)-w(a,b,d)-w(c,d,a)+w(c,d,b))
                assert L%4==0 and bit==L//4%2
                actual+=bit
        assert actual>=prod((n-i)//2 for i in range(4))//4

if __name__=='__main__':
    rng=Random(77419)
    for n in range(5,10):
        if n==5:
            L=[]
            for v in range(n):
                a,*b=[j for j in range(n) if j!=v]
                L.append([(a,)+p for p in permutations(b)])
            L[0]=L[0][:1]
            tests=list(product(*L))
        else:
            tests=[[rng.sample([i for i in range(n) if i!=j],n-1) for j in range(n)] for _ in range(10)]
        for R in tests:cross_check(R,rng)
        print(n,len(tests),'systems, all roots, one sampled rule and edge assignment per root OK')
