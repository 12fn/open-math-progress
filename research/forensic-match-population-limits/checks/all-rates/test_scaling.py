"""Independent finite tests of the genealogical inequalities in scaling.md."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import comb
from functools import lru_cache


@lru_cache(None)
def onto(n,k):
    return sum((-1)**(k-i)*comb(k,i)*i**n for i in range(k+1))


def kernel(D,model):
    # A single current label contributes one parent to each of two loci.
    # Fix the M matching (exchangeability). Sum over slot draws and both bits.
    slots = product(range(D),repeat=2) if model=='U' else ((i,i+1) for i in range(0,D,2))
    table=Counter((p[i],p[j]) for p in slots for i,j in product(range(2),repeat=2))
    den=sum(table.values())
    for i in range(D):
        assert sum(table[i,j] for j in range(D))*D==den
        assert sum(table[j,i] for j in range(D))*D==den
    same=Q(sum(table[i,i] for i in range(D)),den)
    assert same==(Q(D+1,2*D) if model=='U' else Q(1,2))
    return table


def two_loci(D,model):
    table=kernel(D,model)
    left={(i,-1):1 for i in range(D)}
    right={(-1,i):1 for i in range(D)}
    checked=0
    for k1,k2 in product(range(2,min(4,D)+1),repeat=2):
        for h in range(max(0,k1+k2-D),min(k1,k2)+1):
            states={(frozenset(),frozenset()):1}
            for choices in [table]*h+[left]*(k1-h)+[right]*(k2-h):
                new=Counter()
                for (a,b),n in states.items():
                    for (i,j),w in choices.items():
                        new[a|{i} if i>=0 else a,b|{j} if j>=0 else b]+=n*w
                states=new
            den=sum(states.values())
            t=overlap=fail=0
            for (a,b),n in states.items():
                t+=n*(len(a)+len(b)-2)
                if min(len(a),len(b))>1:
                    overlap+=n*len(a&b)
                if len(a)<k1 or len(b)<k2:
                    fail+=n
            assert Q(t,den)<=k1+k2-2-Q(2,D)
            assert Q(overlap,den)<=Q(h,2)+Q(k1*k2,D)
            assert Q(fail,den)<=Q(comb(k1,2)+comb(k2,2),D)
            if not h:
                assert all(n==onto(k1,len(a))*onto(k2,len(b))
                           for (a,b),n in states.items())
            checked+=1
    return checked


def discount(D,m,q):
    # Exact expected discount until complete coalescence, allowing simultaneous mergers.
    d=[Q(0),Q(1)]
    b=1/(1+D*(q**(-m)-1))
    for k in range(2,m+1):
        a=Counter(len(set(w)) for w in product(range(D),repeat=k))
        y=q**m*sum(a[i]*d[i] for i in range(1,k))/(D**k-q**m*a[k])
        assert y>=b**(k-1)
        d.append(y)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    n=sum(two_loci(D,s) for D in (2,4,6,8) for s in 'UM')
    for m in (2,4):
        for D in range(m,13,2):
            for q in [Q(1,8),Q(3,4),Q(1)-Q(1,2*D)]:
                discount(D,m,q)
    print(f'Checked {n} two-locus transitions and the geometric discount bounds.')

