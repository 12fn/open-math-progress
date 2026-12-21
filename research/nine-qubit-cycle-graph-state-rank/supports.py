"""Finite support check for the four-regular-term X lemma. See proof.md §7."""
from itertools import product, combinations
from typing import NamedTuple
import records

bits = (0, 1)
free = frozenset(bits)
choices = (frozenset([0]), frozenset([1]), free)
# For a middle site record its supports in X and Z. The last entry
# includes both Y rays and all non-Pauli rays.
local = [(x,free) for x in choices[:2]] + [(free,z) for z in choices[:2]] + [(free,free)]
all_bell = frozenset(product(bits, repeat=2))


def shift(s, t):
    return frozenset(x ^ t for x in s)


def bell(f, g):
    # When at least one factor is an X or Z ray this is exact.
    x,z = f
    y,w = g
    return frozenset((a^b,c^d) for a,b,c,d in product(x,w,z,y))


def middle():
    for f,g in product(local, repeat=2):
        if f == g == (free,free):
            # At least two labels. Both parities must vary.
            yield f,g,frozenset([(0,0),(1,1)])
            yield f,g,frozenset([(1,0),(0,1)])
            for k in range(3,5):
                for h in combinations(sorted(all_bell),k):
                    yield f,g,frozenset(h)
        else:
            yield f,g,bell(f,g)


class State(NamedTuple):
    s: int
    x: frozenset
    u: frozenset
    f: tuple
    g: tuple
    v: frozenset
    y: frozenset
    h: frozenset


def projections(t):
    s,x,u,f,g,v,y,h = t
    for word in range(3):
        out = [set(),set()]
        for (p,q),i,j in product(h,x,y):
            if word == 0:
                out[p^s^i].add((s,i,q))
            elif word == 1:
                out[q^s^j].add((s,j,p))
            else:
                out[i^j^p^q].add((i,j,p))
        yield out


def states():
    for s,x,y in product(bits,choices,choices):
        u,v = shift(x,s),shift(y,s)
        for f,g,h in middle():
            t = State(s,x,u,f,g,v,y,h)
            if all(c for c,w in projections(t)) and any(p in u and q in v for p,q in h):
                yield t


def forced(a,b,sites):
    # sites of a, complement of b. Both terms have X+ at 0 and hit K.
    def take(i):
        return a if i in sites else b
    s = take(1).s
    if s != take(8).s:
        return False
    left = shift(take(2).x,s) & take(3).u
    right = shift(take(7).y,s) & take(6).v
    if not (left and right):
        return False
    if (4 in sites)==(5 in sites):
        h = take(4).h
    else:
        f,g = take(4).f,take(5).g
        if f == g == (free,free):
            return False
        h = bell(f,g)
    return sum(p in left and q in right for p,q in h) == 1


cuts = [tuple(map(int,w)) for w in '1358 1468 1368 1458 2458 1457 1467'.split()]


def edge(a,b):
    for i,A in enumerate(cuts):
        ab,ba = forced(a,b,A),forced(b,a,A)
        if (ab and ba) or (i<2 and (ab or ba)):
            return False
        if i == 4 and ((ab and b.y != free) or (ba and a.y != free)):
            return False
        if i == 5 and ((ab and b.x != free) or (ba and a.x != free)):
            return False
        if i == 6 and ((ab and a.y != free and b.x != free)
                       or (ba and b.y != free and a.x != free)):
            return False
    return True


def no_unique(rows):
    # Nonzero coefficients on these rows could cancel only if every
    # coordinate occurs at least twice.
    return all(sum(h in r for r in rows)>=2 for h in set().union(*rows))


def dependent(rows):
    return any(no_unique(s) for k in range(1,len(rows)+1) for s in combinations(rows,k))


def rank_test(cols):
    for i,group in enumerate(zip(*cols)):
        good,bad = zip(*group)
        # necessary condition for independence
        if len(set().union(*good)) < len(cols):
            return False
        bound = 2 if i<2 else 3
        if not all(dependent(s) for s in combinations(bad,bound+1)):
            return False
    return True


def last_check(a,b,c,d):
    assert c.y == free and c.x != free and c.f[0] != free
    assert d.u == free and d.g[1] == free
    # On 2467, projecting to wrong parity, the X2,X4 support of
    # each R-good term is unchanged. No nontrivial combination can
    # vanish outside the one block of c.
    target = set(product(c.x,c.f[0]))
    others = [set(product(t.x,t.f[0])) - target for t in (a,b,d)]
    assert not dependent(others)


def verify():
    ts = list(states())
    cols = [tuple(projections(t)) for t in ts]
    adj = [set() for _ in ts]
    for i,j in combinations(range(len(ts)),2):
        if edge(ts[i],ts[j]) and rank_test([cols[i],cols[j]]):
            adj[i].add(j)
            adj[j].add(i)
    both = {i for i,t in enumerate(ts) if free not in (t.x,t.y)}
    n = 0
    lines = []
    for a in both:
        for b in adj[a] & both:
            if b <= a:
                continue
            common = adj[a] & adj[b]
            for c in common:
                if ts[c].x==free or not rank_test([cols[a],cols[b],cols[c]]):
                    continue
                for d in common & adj[c]:
                    if ts[d].x!=free or (ts[d].y==free)==(ts[c].y==free):
                        continue
                    g = (a,b,c,d)
                    if all(rank_test([cols[j] for j in sub]) for r in (3,4) for sub in combinations(g,r)):
                        n += 1
                        last_check(*(ts[j] for j in g))
                        lines.append(' '.join(records.xterm(ts[j]) for j in g))
    records.check('x',lines)
    assert len(ts)==494 and n==64
    print('X size four:',len(ts),'types,',n,'patterns before final contradiction, 0 after.')


if __name__ == '__main__':
    verify()
