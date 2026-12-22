"""Independent integer check of the moment inequalities. No generator imports."""
import json
from pathlib import Path
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from fractions import Fraction as Q

unit = 10**6
limits = {'0101':750000, '0102':3000000, '0123':3000000,
          '010102':500000, '010123':500000, '01010202':unit, '01012323':unit}


def rename(word):
    table = {}
    return tuple(table.setdefault(v, len(table)) for v in word)


def lookup(graphs):
    # Relate edge-ordered directed encodings to the certificate keys.
    names = {}
    for g in list(graphs) + ['', '01']:
        edges = tuple(zip(g[::2],g[1::2]))
        assert all(a != b for a,b in edges) and len(g) == 2*len(edges)
        assert set(map(int, g)) == set(range(len(set(g))))
        for p in permutations(edges):
            for e in product(*[(ab,ab[::-1]) for ab in p]):
                code = rename(i for a in e for i in a)
                assert names.setdefault(code,g) == g
    # Independent completeness check by adding one endpoint at a time.
    def extend(w):
        if len(w)%2==0:
            assert w in names
        if len(w)<8:
            for i in range(max(w,default=-1)+2):
                if len(w)%2==0 or w[-1]!=i:
                    extend(w+(i,))
    extend(())
    return names


def times(x,y):
    a = [0]*(len(x)+len(y)-1)
    for i,v in enumerate(x):
        for j,w in enumerate(y):
            a[i+j] += v*w
    return a


@lru_cache(None)
def mass(v,s):
    # Probability of one oriented allocation to s couples, times 2^v.
    # Repeated couple, fixed orientation costs c. A fresh couple costs 1-2jc.
    # The first bit at each vertex was fixed when generating the local splits.
    a = [0]*(v-s)+[2**v]
    for j in range(s):
        a = times(a,[1,-2*j])
    return a


def raw_choices(g,names):
    # At each vertex preselect the partition of its endpoints between two slots.
    # Then insert the two slots jointly into a new or existing ordered pair.
    v = len(set(g))
    pos = [[i for i,u in enumerate(g) if int(u)==j] for j in range(v)]
    counts = Counter()
    labels = [0]*len(g)

    def allocate(j,s):
        if j == v:
            w = []
            for i in range(0,len(g),2):
                a,b = labels[i:i+2]
                if a!=b:
                    w.extend((a,b))
            counts[names[rename(w)],s] += 1
            return
        for first in range(2*s+1):
            labels[pos[j][0]] = first
            for tail in product((first,first^1), repeat=len(pos[j])-1):
                for i,t in zip(pos[j][1:],tail):
                    labels[i] = t
                allocate(j+1,s+int(first==2*s))
    allocate(0,0)
    # 2^v from mass cancels part of the common denominator 2^len(g).
    return counts


def transfer(g,names):
    # Keep loops until AFTER sampling every endpoint. Each loop contributes
    # (1-c), each ordinary edge Z-c. Coefficients here have denominator 4^k.
    counts = raw_choices(g,names)
    result = defaultdict(Counter)
    for (f,s),n in counts.items():
        p = mass(len(set(g)),s)
        for _ in range((len(g)-len(f))//2):
            p = times(p,[1,-1])
        for bits in product((0,1),repeat=len(f)//2):
            w = [v for i,t in enumerate(bits) if t for v in f[2*i:2*i+2]]
            h = names[rename(w)]
            j = bits.count(0)
            for i,z in enumerate(p):
                result[h][i+j] += (-1)**j*n*z
    # Every row can retain its graph with positive probability at c=0.
    assert result[g][0] > 0
    return {h:{i:z for i,z in p.items() if z} for h,p in result.items() if any(p.values())}


def scale(g):
    return 0 if not g else (1 if len(set(g))==2 else 2)


@lru_cache(None)
def substitution(a,b,i):
    # c = (a+b*t)/(1+t). Clear (1+t)^8.
    assert 0<=i<=8
    w = [1]
    for j in range(8):
        w = times(w, [a,b] if j<i else [1,1])
    return w


def verify(cert,show=True):
    assert [(Q(a),Q(b)) for a,b,_ in cert] == [(0,Q(1,16)),(Q(1,16),Q(1,8)),
                                                (Q(1,6),Q(1,6)),(Q(1,4),Q(1,4))]
    largest = cert[0][2]
    names = lookup(largest)
    rows = {g:transfer(g,names) for g in largest}
    assert [sum(len(g)==2*k for g in largest) for k in (2,3,4)] == [3,8,23]
    assert sum(len(g) not in (4,6,8) for g in largest)==0
    for (left,right,W),v in zip(cert,(8,8,6,4)):
        a,b=Q(left),Q(right)
        assert set(W)=={g for g in largest if len(set(g))<=v}
        assert all(type(w)==int and w>0 for w in W.values())
        assert all(W[g]<=n for g,n in limits.items())
        gaps=[]
        for g in W:
            diag=[Q(0)]*9
            others=[Q(0)]*9
            for h,p in rows[g].items():
                if h=='01':
                    continue
                # The residual is R-I. Divide out the power of c common
                # to the row before testing its coefficients.
                p=dict(p)
                if g==h:
                    p[0]=p.get(0,0)-2**len(g)
                poly=[Q(0)]*9
                for i,u in p.items():
                    if u:
                        idx=i+scale(h)-scale(g)-int(len(set(g))==len(g))
                        for j,w in enumerate(substitution(a,b,idx)):
                            poly[j]+=u*w
                if h and h not in W:
                    assert not any(poly)
                    continue
                t=W[h] if h else unit
                for j,z in enumerate(poly):
                    if g==h:
                        diag[j] -= z*t
                    else:
                        others[j] += abs(z)*t
            for j,(d,o) in enumerate(zip(diag,others)):
                assert d>o, (a,b,g,j,d,o)
                gaps.append((d-o)/(2**len(g)*unit*comb(8,j)))
        if show:
            print(f'c in [{a},{b}]  {len(W)} rows  {len(gaps)} strict gaps  minimum {min(gaps)}')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    with open(Path(__file__).with_name('weights.json')) as data:
        verify(json.load(data))

