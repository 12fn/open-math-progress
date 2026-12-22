"""Canonical packings for residues 2,...,q-1. See proof.md section 2."""
from itertools import combinations, combinations_with_replacement, product
from functools import cache
from typing import NamedTuple


def unit(n, i):
    return (0,)*i + (1,) + (0,)*(n-i-1)


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a, b):
    return tuple(x-y for x,y in zip(a,b))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def le(a, b):
    return all(x<=y for x,y in zip(a,b))


def linear(coefs, columns, start):
    answer = list(start)
    for a,col in zip(coefs, columns):
        if a:
            for i,x in enumerate(col):
                answer[i] += a*x
    return tuple(answer)


def minimal_groups(q):
    groups = []
    for j in range(2, q):
        for t in combinations_with_replacement(range(2, q), j):
            if sum(t) % q == 1:
                g = tuple(t.count(i) for i in range(2, q))
                if not any(le(old, g) for old in groups):
                    groups.append(g)
    return groups


def reduce_vector(x, rules):
    while True:
        for a,b in rules:
            if le(a, x):
                x = add(sub(x, a), b)
                break
        else:
            return x


@cache
def complete(q):
    size = q-2
    groups = minimal_groups(q)
    cols = [unit(size,i) for i in range(size)] + groups
    scores = (0,)*size + (1,)*len(groups)
    rules = []

    def connect(x, y):
        if x == y:
            return
        if (-dot(scores, x),x) < (-dot(scores, y),y):
            x,y = y,x
        rules.append((x,y))

    for i,g in enumerate(groups):
        connect(g+(0,)*len(groups), unit(len(cols),size+i))
    # Joinability persists on adding rules, so each pair needs one check.
    j = 0
    while j < len(rules):
        l,r = rules[j]
        for i in range(j):
            a,b = rules[i]
            m = tuple(map(max,l,a))
            connect(reduce_vector(add(r,sub(m,l)),rules),
                    reduce_vector(add(b,sub(m,a)),rules))
        j += 1
    return tuple(cols),scores,tuple(rules)


class Box(NamedTuple):
    start: tuple
    score: int
    cols: tuple
    scores: tuple

    def translate(self, l):
        return linear(l, self.cols, self.start), self.score+dot(l,self.scores)


def split(forbidden, lo, free):
    """Split only coordinates still present in a nontrivial obstruction."""
    active = [a for a in forbidden if all(lo[i]>=v or i in free
                                          for i,v in enumerate(a))]
    if any(le(a,lo) for a in active):
        return
    if not active:
        yield lo, free
        return
    i = max(free, key=lambda j: sum(a[j]>lo[j] for a in active))
    high = max(a[i] for a in active)
    assert high > lo[i]
    for value in range(lo[i],high+1):
        nxt = lo[:i]+(value,)+lo[i+1:]
        yield from split(active,nxt,free if value==high else free-{i})


@cache
def boxes(q):
    cols,scores,rules = complete(q)
    out = []
    for lo,free in split([x for x,_ in rules], (0,)*len(cols), set(range(len(cols)))):
        f = sorted(free)
        out.append(Box(linear(lo,cols,(0,)*(q-2)),dot(lo,scores),
                       tuple(cols[i] for i in f),tuple(scores[i] for i in f)))
    return tuple(out)


def faces(box, c):
    """Disjoint restriction to parameters l with some l_i < c_i."""
    lo = [0]*len(c)
    for i,ci in enumerate(c):
        for j in range(ci):
            lo[i] = j
            b,s = box.translate(lo)
            cols = box.cols[:i]+box.cols[i+1:]
            scores = box.scores[:i]+box.scores[i+1:]
            yield Box(b,s,cols,scores),tuple(lo),i
        lo[i] = max(ci,0)
