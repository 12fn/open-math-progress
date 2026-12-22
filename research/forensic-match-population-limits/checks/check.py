"""Verify the positive pattern counts, polynomials and witnesses. Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import json
import sys


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def labelled(mode, p, d):
    # d actual names (gamete under U, couple under M).
    # Forget the ordering inside a child's U draw, restoring its multiplicity.
    if mode == 'U':
        choices = [(i, j, 1 if i == j else 2)
                   for i, j in combinations_with_replacement(range(d), 2)]
    else:
        choices = [(2*i, 2*i+1, 1) for i in range(d)]
    # Histogram of one individual's transmitted unordered ID multiset.
    # Group identical histograms before taking inner products.
    people = Counter()
    for draws in product(choices, repeat=p):
        hist = Counter()
        for ids in product(*(s[:2] for s in draws)):
            key = (min(ids), max(ids))
            hist[key] += 1
        people[tuple(sorted(hist.items()))] += prod(s[2] for s in draws)
    people = [(dict(h), w) for h, w in people.items()]
    out = Counter()
    for a, wa in people:
        for b, wb in people:
            c = sum(v*b.get(i, 0) for i, v in a.items())
            out[c] += wa*wb
    require(sum(out.values()) == d**((4 if mode == 'U' else 2)*p), 'mass')
    return out


def falling(d, k):
    return prod(d-i for i in range(k))


def moment(rows, mode, p, n, length):
    d, slots = (2*n, 4*p) if mode == 'U' else (n, 2*p)
    return Fraction(sum(v*falling(d,k)*c**length for k,c,v in rows),
                    d**slots * 4**(p*length))


def evaluate(poly, d):
    return sum(x*d**i for i,x in enumerate(poly))


def kernel_g(d):
    s = d*(d+3)
    same = 2*s*s - ((d+1)**4+d-1)
    diff = s*s + (3*d)**2 - (2*(d+1)**2+d-2)
    return Fraction(d*same + 2*d*(d-1)*diff, 16*d**8)


def verify(data):
    keys = [t+x for t in 'hg' for x in 'UM']
    require(set(data) == set(keys + [k+'2poly' for k in keys] + ['h2','g2','tails']), 'fields')
    den = {'hU':(4,2),'hM':(2,1),'gU':(16,6),'gM':(8,3)}
    for k in keys:
        kind, mode = k
        p = 1 if kind == 'h' else 2
        slots = (4 if mode == 'U' else 2)*p
        rows = data[k]
        require(all(len(r)==3 and all(type(v) is int and v>0 for v in r)
                    and r[0]<=slots and r[1]<=4**p for r in rows), k+' range')
        require(len(set((j,c) for j,c,_ in rows))==len(rows), k+' duplicate')
        for d in range(1,slots+1):
            actual = labelled(mode,p,d)
            del actual[0]
            expected = Counter()
            for j,c,v in rows:
                expected[c] += v*falling(d,j)
            require(dict(actual)=={c:v for c,v in expected.items() if v}, f'{k} names={d}')
        poly = data[k+'2poly']
        base, deg = den[k]
        require(len(poly)==deg+1-p and all(type(x) is int for x in poly), k+' polynomial')
        # Polynomial identities after multiplying by D^slots have degree <= slots.
        for n in range(2, slots+3):
            d = 2*n
            one = Fraction(1,d) if p==1 else Fraction(2*d-1,d**3)
            require(moment(rows,mode,p,n,1)==one, k+' one locus')
            two = moment(rows,mode,p,n,2)
            require(two == Fraction(evaluate(poly,d),base*d**deg), k+' expansion')
            if k=='gU':
                require(two == kernel_g(d), 'kernel')
            if k=='hU':
                f = lambda a,b: Fraction(falling(d,b), d**a)
                require(two == (f(4,2)+f(4,1)+2*f(3,1)+f(2,1))/4, 'Fig. 10')
            if k=='hM':
                require(two == Fraction(1,2*d), 'Fig. 11')
    # Verify 5T - D T' by differentiating falling products directly.
    tail = data['tails']
    require(set(tail)=={'3','4','6','8','16'}, 'thresholds')
    for key, poly in tail.items():
        require(len(poly)==5 and all(type(x) is int and x>=0 for x in poly)
                and poly[0]>0, 'sign')
        terms = [(k,c*v) for k,c,v in data['gU'] if c>=int(key)]
        require(all(k<=4 for k,w in terms), 'tail degree')
        for d in range(4,9):
            def derivative(k):
                return sum(prod(d-j for j in range(k) if j!=i) for i in range(k))
            require(sum(w*(5*falling(d,k)-d*derivative(k)) for k,w in terms)
                    == 16*evaluate(poly,d-4), 'shifted derivative '+key)
    for p,kind in enumerate('hg',1):
        r = moment(data[kind+'M'],'M',p,10000,2)/moment(data[kind+'U'],'U',p,10000,2)
        w = data[kind+'2']
        require(all(type(x) is int for x in w) and w==[r.numerator,r.denominator]
                and r < 2**p, kind+' witness')
        print(kind, r, float(r))
    print('PASS')


if __name__=='__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    verify(json.loads(path.read_text()))
