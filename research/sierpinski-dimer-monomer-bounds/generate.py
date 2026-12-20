"""Produce stage-one signatures via tournaments and scaled moments."""
from collections import Counter
from itertools import product
from math import comb
import json

def extend(dist):
    out = Counter()
    for scores, ways in dist.items():
        hist = sorted(Counter(scores).items())
        # How many old vertices of each score get the new edge?
        for inc in product(*(range(c+1) for _, c in hist)):
            nxt = [len(scores)-sum(inc)]
            mult = ways
            for (s,c),u in zip(hist,inc):
                mult *= comb(c,u)
                nxt.extend([s]*(c-u))
                nxt.extend([s+1]*u)
            out[tuple(sorted(nxt))] += mult
    return out

def produce():
    # a[s] = E[(1+2X)^s], b[s] = E[X (1+2X)^s]
    a, b = [1], [0]
    for s in range(1,12):
        b.append(2*s*a[-1])
        a.append(a[-1]+2*b[-2])
    dist = {():1}
    rows = {}
    for n in range(1,13):
        dist = extend(dist)
        if n < 3:
            continue
        edges = n*(n-1)//2
        assert sum(dist.values()) == 2**edges
        total = [0]*(n+1)
        for scores,ways in dist.items():
            assert sum(scores) == edges
            poly = [ways]
            for s in scores:
                poly = [a[s]*x+b[s]*y for x,y in zip(poly+[0],[0]+poly)]
            total = [x+y for x,y in zip(total,poly)]
        row = []
        for k, coeff in enumerate(total):
            value, rem = divmod(coeff, (2**edges)*comb(n,k))
            assert rem == 0
            row.append(value)
        assert (n-1)*row[1]*row[-2] <= n*row[-1]*row[0]
        rows[str(n-1)] = row
    return rows

if __name__ == '__main__':
    print(json.dumps(produce(),indent=2))
