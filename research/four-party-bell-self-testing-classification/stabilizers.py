"""Exact orbit of each supplied witness, modulo signs of individual vectors."""
from itertools import permutations

from walsh import base, param, unit, tables

if not __debug__:
    raise RuntimeError("assertions required")


def relabel(n, g):
    # Represent lines by their doubled phases, dividing imaginary parts by
    # the same positive sqrt(r) in all slots. Assign small labels by equality.
    f, r, _, _, lines = param(n, g)
    assert unit(r, f)
    seen = []
    def label(x, y, d):
        assert unit(d, f)
        for j,(a,b,c) in enumerate(seen):
            u,v = (x*c-a*d) % f, (y*c-b*d) % f
            if not u and not v:
                return j
            assert unit(u, f) or unit(v, f)
        seen.append((x,y,d))
        return len(seen)-1
    return {(i,swap,neg):label((-1)**swap*(a*a-r*b*b),(-1)**neg*2*a*b,a*a+r*b*b)
            for i,(a,b) in enumerate(lines) for swap in (0,1) for neg in (0,1)}


def stabilizers(n):
    E = base.E
    C = {x:base.c(n,x) for x in E}
    for p in permutations(range(5)):
        B = {x:sum(((x >> j) & 1) << i for i,j in enumerate(p)) for x in E}
        for a in E:
            sign = C[0]*C[a]
            k = sum(1 << i for i in range(4) for x in [16+(1<<i)]
                    if C[x]*C[B[x]^a] != sign)
            if all(C[x]*C[B[x]^a] == sign*(-1)**((x&k).bit_count()) for x in E):
                yield p,a,k
                yield p,a,k^31


def orbit(n, g):
    labels = relabel(n,g)
    tuples = set()
    total = 0
    for p,a,k in stabilizers(n):
        total += 1
        w = [None]*5
        for i,j in enumerate(p):
            w[j] = labels[i,(a >> i) & 1,(k >> j) & 1]
        tuples.add(tuple(w))
    for omitted in range(5):
        assert len({w[:omitted]+w[omitted+1:] for w in tuples}) == len(tuples)
    assert total % len(tuples) == 0
    return total, len(tuples)


if __name__ == '__main__':
    detail = tables()
    print('seed  maps  distinct images')
    maps = 0
    for _,g,groups in base.read('base/table.json'):
        for key,L in groups.items():
            n = int(key)
            total, count = orbit(n,g)
            maps += total
            for N in L:
                _,kind,_ = detail[N]
                if kind.endswith('points'):
                    assert kind == str(count)+' points'
                elif n:
                    assert count > 2
            print(f'{n:5} {total:5} {count:6}')
    print(maps,'signed maps checked at all five choices of auxiliary slot.')

