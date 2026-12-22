"""End-to-end exact tests. The universal certificate is checked in check.py."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
import json
from pathlib import Path
import graphs
import check


@lru_cache(None)
def u_counts(g):
    """Enumerate words, then equalities of the independent U slots actually used."""
    words = Counter()
    for bits in product(range(2),repeat=len(g)):
        slots = [2*int(i)+b for i,b in zip(g,bits)]
        words[graphs.canonical(zip(slots[::2],slots[1::2]))] += 1
    terms = Counter()
    for f,n in words.items():
        v = len(set(f))
        for colors in graphs.parts(v):
            h = graphs.canonical((colors[i],colors[j]) for i,j in graphs.es(f)
                                 if colors[i]!=colors[j])
            terms[h,v,len(set(colors))] += n
    return terms


def transition(g,D,mode):
    out = defaultdict(Q)
    if mode=='U':
        for (h,v,k),n in u_counts(g).items():
            out[h] += Q(n*prod(D-i for i in range(k)),2**len(g)*D**v)
    else:
        for h,p in graphs.raw(g).items():
            out[h] = sum(a/D**i for i,a in p.items())
    assert min(out.values())>=0 and sum(out.values())==1
    return {h:v for h,v in out.items() if v}


def raw_moments(T,r):
    """Solve (1) directly, with the diagonal set to 1 throughout."""
    m={'':Q(1)}
    for k in range(1,5):
        gs=[g for g in T if len(g)==2*k]
        rows=[]
        for g in gs:
            rows.append([Q(g==h)-r**k*T[g].get(h,0) for h in gs]+
                        [r**k*sum(w*m[h] for h,w in T[g].items() if h in m)])
        m.update(zip(gs,graphs.solve(rows)))
    for g in T:
        assert m[g]==r**(len(g)//2)*sum(w*m[h] for h,w in T[g].items())
        assert 0<m[g]<1
    return m


@lru_cache(None)
def subgraphs(g):
    counts=Counter()
    for mask in product(range(2),repeat=len(g)//2):
        counts[graphs.canonical(e for e,b in zip(graphs.es(g),mask) if b)] += 1
    return counts


def center(raw,x):
    return {g:sum(n*(-x)**((len(g)-len(f))//2)*(1+x)**(len(f)//2)*raw[f]
                  for f,n in subgraphs(g).items()) for g in raw}


def compare_rows(names):
    """Independent coefficient comparison on every row before substituting c."""
    R = {}
    for g in graphs.allgraphs(2)+graphs.allgraphs(3)+graphs.allgraphs(4):
        p = check.transfer(g,names)
        R[g] = {h:{i:Q(t,2**len(g)) for i,t in v.items()} for h,v in p.items()}
        assert R[g]==graphs.row(g)
    return R


def check_caps(R,m,c,r):
    for g in m:
        if len(g)<4:
            continue
        z=Q(0)
        for h,p in R[g].items():
            w=sum(a*c**i for i,a in p.items())
            if w:
                z+=w*m[h]
        assert m[g]==r**(len(g)//2)*z
    if c<Q(1,2):
        for g,cap in check.limits.items():
            assert abs(m[g])<=Q(cap,10**6)*c**check.scale(g)*r**(len(g)//2)


def majorants(L,c,r,x):
    """Reconstruct (6) and (9) independently by binomial expansion."""
    U=M=Q(0)
    # Worst-case coefficients of the joint quadratic replacement.
    A=Q(3,4)*c
    B=3*r**2*c**2
    cubic=c**2/2
    fourth=c**2
    caps=[[1,0,A],[0,B,cubic],[A,cubic,fourth]]
    for k in range(L+1):
        y=2**(L-k)
        a=4*c*(y*y-1)+6*c**2*y*y*(2**k-2) if k else 4**L-4
        if k==0:
            b=4*c*(y-1)+3*(y-2)
        elif k==1:
            b=4*c*(y-1)
        else:
            b=Q(17,2)*c*(y-1)+3*y*c**2*(2**k-1-k+(6*r**2 if k==2 else 2**k-2-k))
        if (k,L)!=(2,2):
            assert a>b
        U += comb(L,k)*x**(L-k)*a
        M += comb(L,k)*x**(L-k)*b
    # Directly compute the sibling term and all mixed products of Q's.
    def weights(n,s):
        return [s**n,n*s**(n-1),(s+1)**n-s**n-n*s**(n-1)]
    mixed=Q(0)
    for i in range(1,L):
        v=weights(i,x)
        w=weights(L-i,x)
        mixed+=comb(L,i)*sum(v[p]*w[q]*caps[p][q] for p in range(3) for q in range(3))
    v=weights(L,1+2*x)
    assert M==4*c*(v[0]+v[2]*A-(1+x)**L)+3*mixed
    J2=6*c*c*(1-c)
    J4=c**3
    J1=4*c-2*J2-4*J4
    J0=1-J1-J2-J4
    assert min(J0,J1,J2,J4)>=0
    lower=sum(p*(4*x+j)**L for j,p in enumerate((J0,J1,J2,0,J4)))-4*c*(x+1)**L-4*(1-c)*x**L
    assert lower>=U>M
    return lower,U,M


def run():
    with open(Path(__file__).with_name('weights.json')) as f:
        names=check.lookup(json.load(f)[0][2])
    R=compare_rows(names)
    print('All 34 centered transfer rows agree as polynomials.')
    cases=0
    previous={}
    for N in [1,2,3,4,5,8,9,100,10000]:
        D=2*N
        c=Q(1,D)
        states=[g for k in range(1,5) for g in graphs.allgraphs(k) if len(set(g))<=D]
        T={mode:{g:transition(g,D,mode) for g in states} for mode in 'UM'}
        for q in [Q(1,10000),Q(1,2),Q(9,10),Q(1)-Q(1,4*N),Q(999999,1000000)]:
            r=q*q
            x=r*c/(1-r)
            h=x/(1+x)
            u,m=[raw_moments(T[z],r) for z in 'UM']
            assert u['01']==m['01']==h
            assert all(u[g]>=h**(len(g)//2) for g in states)
            check_caps(R,center(m,x),c,r)
            for L in [2,3,4]:
                g='01'*L
                assert m[g]<2**(L-1)*u[g]
                if N==2 and q==Q(1,2) and L==3:
                    # Endpoint 32/29 follows from ../../proof.md, Section 3.
                    assert 29*m[g]>32*u[g]
                if q in [Q(1,10000),Q(1,2),Q(9,10),Q(999999,1000000)]:
                    assert m[g]/u[g]>previous.get((q,L),0)
                    previous[q,L]=m[g]/u[g]
                cases+=1
                if N==1:
                    assert m[g]==h**L
                    continue
                lower,U,M=majorants(L,c,r,x)
                b=r**L/4**(L-1)
                common=4*c*(1+x)**L
                actU=(1-(1-c)*b)*(4*(1+x)/r)**L*u[g]-common
                actM=(1-(1-2*c)*b)*2*(2*(1+x)/r)**L*m[g]-common
                assert actU>=lower>=U>M>=actM
            if N>=2:
                for L in [5,10,19,40]:
                    majorants(L,c,r,x)
    print(f'{cases} exact comparisons of the original probabilities passed.')
    print('Joint products, moment recursions, scaling and independent expansions passed.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    run()
