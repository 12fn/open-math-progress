#!/usr/bin/env python3
"""Standalone checker. Uses only the three text certificates and Python 3 stdlib."""
from functools import cache
from itertools import permutations, product
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys


def families(vertices):
    """All disjoint cycle families as arc sets, with inclusion-exclusion sign."""
    if not vertices:
        yield frozenset(), 1
        return
    v, rest = vertices[0], vertices[1:]
    yield from families(rest)             # v unused
    for length in range(1, len(rest)+1):
        for path in permutations(rest, length):
            cycle = frozenset(zip((v,) + path, path + (v,)))
            for arcs, sign in families(tuple(i for i in rest if i not in path)):
                yield cycle | arcs, -sign


def shape(arcs):
    if not arcs:
        return 1
    links = dict(arcs)
    lengths = []
    while links:
        v = next(iter(links))
        k = 0
        while v in links:
            v = links.pop(v)
            k += 1
        lengths.append(k)
    return int("".join(str(k) for k in sorted(lengths,reverse=True)))


def classes(n):
    V = tuple(range(n))
    all_pairs = set(permutations(V, 2))
    choices = list(families(V))
    if len(choices) != factorial(n) or len({arcs for arcs,_ in choices}) != factorial(n):
        raise ValueError("cycle coverage")
    result = {}
    split = {arcs: {} for arcs,_ in choices}
    for (left, s), (right, t) in product(choices, repeat=2):
        # Swap the two sides when necessary. Visit both orientations even
        # when one can be inferred from the other by symmetry.
        x, y = (left,right) if len(left) >= len(right) else (right,left)
        rev = {(b,a) for a,b in y}
        if x & rev:
            continue
        R = {a for a,b in x}
        C = {a for a,b in y}
        free = all_pairs - x - rev
        # Try every column order with active columns first.
        variants = []
        for front in permutations(C):
            for back in permutations(set(V)-C):
                f = {v: 2**j for j,v in enumerate(front+back)}
                table = [2**n if i in R else 0 for i in V]
                for i,j in free:
                    table[i] += f[j]
                variants.append(tuple(sorted(table)))
        key = (n,len(C),*min(variants))
        result[key] = result.get(key,0) + s*t
        part = split[x]
        part[key] = part.get(key,0) + s*t
    return result,split


@cache
def orders(n, active, incoming, ordinary, special):
    """Count actual rankings. Labels 0,1,... name distinct local candidates."""
    if special and not active:
        return 0
    partner = 0
    threshold = int(active)  # label 1 when active, else partner
    source = threshold+1 if incoming else None
    first = 1+threshold+int(incoming)
    last = first+special+ordinary
    if last > n or incoming not in (0,1):
        raise ValueError("impossible incidences")
    ways = 0
    for rank in permutations(range(n)):
        if active and rank[partner] > rank[threshold]:
            continue
        if incoming and rank[source] > rank[partner]:
            continue
        if any(rank[z] > rank[threshold] for z in range(first,last)):
            continue
        if any(rank[z] < rank[partner] for z in range(first,first+special)):
            continue
        ways += 1
    return ways


def verify_local(n):
    # A separate cross-check of the closed form. The enumerator itself
    # always uses actual permutations as the source of list counts.
    for a,r in product((0,1), repeat=2):
        m = n-1-a-r
        for b in range(m+1):
            for t in range(b*a+1):
                h = orders(n,a,r,b-t,t)
                denom = (1+a+r+b)*(1+t)
                if a and r:
                    denom *= 2+t
                if h*denom != factorial(n):
                    raise ValueError("single-list count mismatch")


def evaluate(n,l,*rows):
    """Sum over edge markings by a memoized row recursion."""
    active = [r >= 2**n for r in rows]
    adj = [[j for j in range(n) if r & (2**j)] for r in rows]
    cin = [n-1-int(j<l)-sum(j in a for a in adj) for j in range(n)]

    @cache
    def visit(i, ordinary, special):
        if i == n:
            answer = 1
            for j in range(n):
                answer *= orders(n,j<l,cin[j],ordinary[j],special[j])
            return answer
        options = [(0,1,2) if active[i] and j<l else (0,1) for j in adj[i]]
        incoming = n-1-int(active[i])-len(adj[i])
        answer = 0
        for marks in product(*options):
            p, q = list(ordinary), list(special)
            for j,mark in zip(adj[i],marks):
                if mark == 1:
                    p[j] += 1
                if mark == 2:
                    q[j] += 1
            u,v = marks.count(1),marks.count(2)
            term = orders(n,active[i],incoming,u,v)*visit(i+1,tuple(p),tuple(q))
            answer += -term if u%2 else term
        return answer

    answer = visit(0,(0,)*n,(0,)*n)
    visit.cache_clear()
    return answer


def lines(path):
    return [tuple(map(int,line.split())) for line in path.read_text().splitlines()]


def verify(directory):
    given = lines(directory / 'graphs.txt')
    counts = lines(directory / 'counts.txt')
    if len(counts) != 5:
        raise ValueError("need exactly five census records")
    sub = lines(directory / "subtotals.txt")
    index = 0
    for n in range(1,6):
        verify_local(n)
        per = 0
        table,split = classes(n)
        masses = {}
        for key,coeff in sorted(table.items()):
            if index >= len(given) or given[index][:-1] != (*key,coeff):
                raise ValueError(f"bad class or coefficient at record {index+1}")
            mass = evaluate(*key)
            if mass != given[index][-1]:
                raise ValueError(f"bad mass at record {index+1}, expected {mass}")
            masses[key] = mass
            per += coeff*mass
            index += 1
        if n == 5:
            groups = {}
            for arcs,parts in split.items():
                subtotal = sum(masses[key]*v for key,v in parts.items())
                groups.setdefault(shape(arcs),[]).append(subtotal)
            if [k for k,_,_ in sub] != [1,2,3,4,22,32,5] or set(groups) != {k for k,_,_ in sub}:
                raise ValueError("incorrect cycle types")
            for k,m,value in sub:
                if groups[k] != [value]*m:
                    raise ValueError(f"incorrect multiplicity or subtotal for type {k}")
            if sum(m*value for _,m,value in sub) != per:
                raise ValueError("subtotal mismatch")
        total = per*factorial(n)
        size = factorial(n)**(2*n)
        p = Fraction(total,size)
        if counts[n-1] != (n,per,total,size,p.numerator,p.denominator):
            raise ValueError(f"wrong census for n={n}")
        print(f"n={n}  classes={len(table)}  fixed={per}  total={total}  probability={p}")
    if index != len(given):
        raise ValueError("extra graph records")


if __name__ == "__main__":
    try:
        verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path("cert"))
    except (OSError,ValueError) as err:
        sys.exit(f"REJECT: {err}")
    print("ACCEPT")
