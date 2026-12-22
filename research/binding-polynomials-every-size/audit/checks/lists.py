"""Brute subset sums, both literal arrays and symmetry representatives."""
from itertools import product, combinations, combinations_with_replacement
from math import comb

def profile(column):
    out = []
    for k in range(len(column)+1):
        sums = [sum(s) for s in combinations(column,k)]
        m = max(sums)
        out.append((m,sums.count(m)))
    assert out[0] == out[-1] == (0,1)
    return out

def search(n,r,quotient):
    values = range(-r,r+1)
    generate = combinations_with_replacement(values,n) if quotient else product(values,repeat=n)
    cols = [v for v in generate if sum(v)==0]
    profiles = [profile(v) for v in cols]
    types = [sorted(v) for v in cols]
    idx = range(len(cols))
    triples = combinations_with_replacement(idx,3) if quotient else product(idx,repeat=3)
    count = passes = two = single = 0
    for a,b,c in triples:
        count += 1
        ok = True
        for k in range(1,n):
            x,u = profiles[a][k]
            y,v = profiles[b][k]
            z,w = profiles[c][k]
            m = max(x,y,z)
            hits = (m==x)*u+(m==y)*v+(m==z)*w
            if hits < 3:
                ok = False
                # Literal enumeration includes every rank even after a failure.
                if quotient: break
            elif not quotient and hits == 3:
                used = (m==x)+(m==y)+(m==z)
                two += (used==2)
                single += (used==1)
        assert ok == (types[a]==types[b]==types[c]), (cols[a],cols[b],cols[c])
        passes += ok
    assert count == (comb(len(cols)+2,3) if quotient else len(cols)**3)
    print('representatives' if quotient else 'all', n, r, len(cols), count, passes,
          '' if quotient else ('local exactly 3 from 2 / 1',two,single), flush=True)
    return count, passes

print('mode n bound columns arrays passing')
for q,grid in [(False,[(n,2) for n in range(1,5)]+[(5,1),(6,1)]),
               (True,[(n,3) for n in range(2,11)])]:
    totals = [search(n,r,q) for n,r in grid]
    print('totals', list(map(sum,zip(*totals))))
