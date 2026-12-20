"""Standalone integer checker. Run in the workspace root with Python 3.
Monomials are lists of variable names, using interleaved coordinates.
"""
import json
import sys
from itertools import combinations, product
from pathlib import Path
from math import factorial


def require(ok, message):
    if not ok:
        raise ValueError(message)


def support(n):
    triples = [(3*i, 3*i+1, 3*i+2) for i in range(n)]
    polys = [[(), (0,)] + [(a,w,w,w) for a,b,w in triples],
             [(), (1,)] + [(b,w,w,w) for a,b,w in triples]]
    polys.extend([(), (a,a,w,w), (b,b,w,w)] for a,b,w in triples)
    polys.extend([(), (0,), (a,)] for a,b,w in triples[1:])
    polys.extend([(), (1,), (b,)] for a,b,w in triples[1:])
    powers = sum(len(p) for p in polys)
    base = 10**12
    require(base > 2*factorial(3*n)*3**(3*n)+1, "height separation")
    result = []
    for poly in polys:
        terms = []
        for monomial in poly:
            powers -= 1
            terms.append([monomial.count(i) for i in range(3*n)] + [base**powers])
        result.append(terms)
    return result


def solve(a):
    # Bareiss elimination, then back substitution with denominator |det|.
    d = len(a)
    scale = 1
    for k in range(d-1):
        if not a[k][k]:
            l = next((i for i in range(k+1,d) if a[i][k]), None)
            if l is None:
                return None
            a[l], a[k] = a[k], a[l]
        pivot = a[k][k]
        for i in range(k+1,d):
            s = a[i][k]
            if s == 0 and pivot == scale:
                continue
            for j in range(k+1,d+1):
                a[i][j] = (a[i][j]*pivot - s*a[k][j])//scale
        scale = pivot
    det = abs(a[-1][-2])
    if not det:
        return None
    x = [0]*d + [det]
    for i in reversed(range(d)):
        numerator = -sum(x[j]*a[i][j] for j in range(i+1,d+1))
        x[i], rem = divmod(numerator, a[i][i])
        require(rem == 0, "inexact back substitution")
    return x


def verify(n, certificate):
    rows = support(n)
    options = []
    for r in rows:
        options.append([((i,j), [a-b for a,b in zip(r[i], r[j])])
                        for i,j in combinations(range(len(r)), 2)])
    require(type(certificate) is list, "cell list expected")
    supplied = set()
    for item in certificate:
        require(type(item) is list and len(item) == len(rows), "bad number of rows")
        for edge in item:
            require(type(edge) is list and len(edge) == 2 and
                    all(type(a) is int for a in edge), "bad edge")
        key = tuple(map(tuple, item))
        require(key not in supplied, "duplicate cell")
        supplied.add(key)
    total = 0
    for candidate in product(*options):
        u = solve([v.copy() for _,v in candidate])
        if u is None:
            continue
        for terms, ((i,j),_) in zip(rows, candidate):
            costs = [sum(a*b for a,b in zip(term,u)) for term in terms]
            require(costs[i] == costs[j], "bad solve")
            low = min(costs)
            if costs[i] > low:
                break
            require(costs.count(low) == 2, "extra tie")
        else:
            key = tuple(pair for pair,_ in candidate)
            require(key in supplied, f"missing cell at n={n}")
            supplied.remove(key)
            total += u[-1]
    require(not supplied, "spurious cell")
    require(total == (9*n*n+n+2)*2**(n-1), "wrong mixed volume")
    print(f"n={n}  mixed cells={len(certificate)}  volume={total}")


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "repeated JSON key")
    return dict(pairs)


def check(raw):
    data = json.loads(raw, object_pairs_hook=unique)
    require(type(data) is dict and set(data) == {'1','2','3'}, "wrong cases")
    for n in (1,2,3):
        verify(n, data[str(n)])


if __name__ == '__main__':
    check(Path(sys.argv[1] if len(sys.argv)>1 else 'checks/cells.json').read_text())
