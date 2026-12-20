"""Standalone verifier. Python 3.9+, standard library, no generator import."""
from functools import cache
from math import comb
import json
import sys

@cache
def perfect(s):
    if s == 0:
        return 1
    if s == 1:
        return 0
    return (s-1)*perfect(s-2)

@cache
def local(forced, free):
    # Pair all forced corners, with any subset of the optional corners.
    if free == 0:
        return perfect(forced)
    return local(forced,free-1)+local(forced+1,free-1)

@cache
def finish(load):
    # Unprocessed cliques. A load counts required junctions from earlier cliques.
    if not load:
        return (1,)
    p = load[0]
    r = len(load)-1
    ans = [0]*(r+2)
    for mask in range(1 << r):
        # Bits require the corresponding later clique to cover this junction.
        q = [load[t+1]+((mask >> t)&1) for t in range(r)]
        free = r-sum(q)+sum(load[1:])
        absent = local(p,free)
        present = local(p+1,free)
        for k,w in enumerate(finish(tuple(sorted(q)))):
            ans[k] += absent*w
            ans[k+1] += present*w
    return tuple(ans)

def distinct(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate key")
    return dict(pairs)

def verify(data):
    if type(data) is not dict or set(data) != {str(d) for d in range(2,12)}:
        raise ValueError("wrong dimensions")
    for n in range(3,13):
        row = data[str(n-1)]
        if type(row) is not list or len(row) != n+1:
            raise ValueError("wrong signature length")
        totals = finish((0,)*n)
        for j,x in enumerate(row):
            if type(x) is not int or x <= 0 or x*comb(n,j) != totals[j]:
                raise ValueError(f"bad count d={n-1}, j={j}")
        for j in range(1,n):
            if row[j]**2 <= row[j-1]*row[j+1]:
                raise ValueError(f"not strictly log-concave d={n-1}, j={j}")
        if (n-1)*row[1]*row[-2] > n*row[0]*row[-1]:
            raise ValueError(f"initial gap too large d={n-1}")
        print(f"verified d={n-1}, all counts positive, all adjacent minors strict, gap checked")

if __name__ == '__main__':
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else 'certificate.json') as f:
            verify(json.load(f, object_pairs_hook=distinct))
    except ValueError as err:
        sys.exit(f"REJECT: {err}")
