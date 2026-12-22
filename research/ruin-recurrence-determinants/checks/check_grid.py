"""Standalone verifier. Integer event counts, two full systems, Bareiss elimination."""
import json
import sys
from fractions import Fraction
from pathlib import Path


def bareiss(mat):
    a = [row[:] for row in mat]
    m = len(a)
    last = sign = 1
    for k in range(m-1):
        if not a[k][k]:
            i = next((i for i in range(k+1, m) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, m):
            for j in range(k+1, m):
                a[i][j], r = divmod(pivot*a[i][j] - a[i][k]*a[k][j], last)
                if r:
                    raise ArithmeticError('inexact division')
        last = pivot
    return sign*a[-1][-1]


def systems(x, y, n):
    events = [(i,j,u*v) for i,u in enumerate(x) for j,v in enumerate(y or [1]) if u*v]
    total = sum(w for i,j,w in events)
    d = 4-min(i+j for i,j,_ in events) if y else 2
    size = n+d
    def unit(i):
        return [int(i == j) for j in range(size)]
    constraints = []
    if y:
        # Balance entries simplified via disjoint event counts.
        counts = [total, sum(w for i,j,w in events if j <= 1 or (i == 0 and j == 2)),
                  sum(w for i,j,w in events if j == 0 or (i == 0 and j == 1)),
                  sum(w for i,j,w in events if i+j == 0)]
        constraints.append(counts[:d]+[0]*n)
    for u in range(n):
        r = [0]*size
        r[u] = total
        for i,j,w in events:
            mid = u+2-i
            end = mid+2-j if y else mid
            if mid > 0 and end > 0:
                r[end] -= w
        constraints.append(r)
    inputs = [unit(i) for i in range(size-len(constraints))]
    if y:
        outputs = [unit(i) for i in range(n+1, size)]
        for row in outputs:
            row[n] = -1
    else:
        outputs = [unit(n), unit(n+1)]
    return Fraction(bareiss(constraints+outputs), bareiss(constraints+inputs))


def expected():
    # Independent enumeration via base-three digits and binary masks.
    keys = {((1,) + tuple((q//3**i)%3 for i in range(4)), ()) for q in range(81)}
    for mask in range(128):
        a,b,c,d,e,f,g = [(mask>>i)&1 for i in range(7)]
        x, y = (a,1,b,c,d), (e,1,f,g)
        if (a or e) and ((1+2*b+3*c+4*d)*sum(y)+(1+2*f+3*g)*sum(x) < 4*sum(x)*sum(y)):
            keys.add((x,y))
    return keys


def check(rows):
    todo = expected()
    counts = [0,0,0,0]
    for x,y,cert in rows:
        if (any(type(a) is not list for a in (x,y,cert)) or len(cert)!=11
                or any(type(t) is not int for t in x+y)):
            raise ValueError('bad case')
        key = (tuple(x),tuple(y))
        if key not in todo:
            raise ValueError('unexpected or duplicate case')
        todo.remove(key)
        kind = 0 if not y else 1 if x[0]*y[0] else 2 if y[0] else 3
        counts[kind] += 1
        prev = 1
        for n, value in enumerate(cert):
            D = systems(x,y,n)
            if value != str(D):
                raise ValueError(f'determinant mismatch {key}, n={n}')
            signed = D * ((-1)**n if kind == 0 else (-1)**(n+1) if kind == 1 else 1)
            if signed < prev:
                raise ValueError('sign or adjacent bound failed')
            prev = signed
    if todo or counts[:2] != [81,32] or sum(counts[2:]) != 56:
        raise ValueError('incomplete grid')
    return counts


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]/'certificates/grid.jsonl'
    with path.open() as stream:
        print('Verified n=0..10, homogeneous, (8), (9) X min 1, (9) Y min 1:', check(map(json.loads,stream)))
