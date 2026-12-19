#!/usr/bin/env python3
"""Independent certificate checker for the 3-D polynomial.
Enumerate uncoloured trees, then all partitions. No use of path expansion.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys


def adjacency(t):
    g = [[] for _ in range(len(t)+1)]
    for j,(u,v) in enumerate(t):
        g[u].append((v,j))
        g[v].append((u,j))
    return g


def root_type(g,v,p=-1):
    return tuple(sorted(root_type(g,u,v) for u,_ in g[v] if u!=p))


def shapes():
    layer = [()]
    for edges in range(1,10):
        other = {}
        for t in layer:
            for v in range(edges):
                s = t+((v,edges),)
                graph = adjacency(s)
                key = min(root_type(graph,u) for u in range(edges+1))
                other[key] = s
        layer = list(other.values())
        if edges>=3:
            yield from layer


def automorphisms(t,g):
    # Backtrack over vertex images along the original leaf-growth order.
    typ = [root_type(g,v) for v in range(len(g))]
    def visit(f,h):
        if len(f) == len(g):
            yield h
            return
        parent = t[len(h)][0]
        for u,j in g[f[parent]]:
            if u not in f and typ[u] == typ[len(f)]:
                yield from visit(f+[u],h+[j])
    for w in range(len(g)):
        if typ[w] == typ[0]:
            yield from visit([w],[])


def partitions(g):
    # Intersect all containing paths to get the mandatory edges of each span.
    paths = set()
    def walk(v,mask):
        for u,i in g[v]:
            if not mask & (1<<i):
                larger = mask | (1<<i)
                paths.add(larger)
                walk(u,larger)
    for v in range(len(g)):
        walk(v,0)
    support = {}
    for path in paths:
        mask = path
        while mask:
            support[mask] = support.get(mask,path) & path
            mask = (mask-1) & path
    full = (1<<(len(g)-1))-1
    forbidden = [sum(1<<i for u,i in row) for row in g if len(row)==2]
    allowed = {s for s in support if all(s & m != m for m in forbidden)}
    for a,b in combinations(sorted(allowed),2):
        if a & b:
            continue
        c = full ^ (a|b)
        if c<=b or c not in allowed:
            continue
        # Remove an axis whose required edges other than its own were
        # removed earlier, until no axis remains or no choice exists.
        remaining = {a,b,c}
        active = full
        while remaining:
            cut = next((s for s in remaining if support[s] & active == s),0)
            if not cut:
                break
            remaining.remove(cut)
            active ^= cut
        if not remaining:
            yield (a,b,c)


def inventory():
    # Burnside on each *uncoloured* tree before quotienting partitions.
    weights = {}
    for t in shapes():
        g = adjacency(t)
        valid = list(partitions(g))
        if not valid:
            continue
        group = list(automorphisms(t,g))
        for h in group:
            def transform(mask):
                return sum(1<<j for i,j in enumerate(h) if mask & (1<<i))
            orbits = []
            unseen = set(range(len(t)))
            while unseen:
                x = min(unseen)
                mask = 0
                while x in unseen:
                    unseen.remove(x)
                    mask |= 1<<x
                    x = h[x]
                orbits.append(mask)
            for blocks in valid:
                if all(transform(b) in blocks for b in blocks):
                    key = tuple(sorted(tuple((b&o).bit_count() for b in blocks) for o in orbits))
                    weights[key] = weights.get(key,Fraction(0)) + Fraction(1,len(group))
    return weights


def verify(certificate):
    hist = inventory()
    if type(certificate) != dict or set(certificate) != {'schemes','newton'}:
        return False
    if type(certificate['schemes']) != int or certificate['schemes'] != sum(hist.values()):
        return False
    # Direct trivariate multiplication, retaining exponents through 15.
    values = {(r,q):Fraction(0) for r in range(3) for q in range(1,15)}
    for pattern, multiplicity in hist.items():
        dp = {(0,0,0):1}
        for i,j,k in pattern:
            nxt = {}
            for (x,y,z), count in dp.items():
                u,v,w = x+i,y+j,z+k
                while max(u,v,w)<=15:
                    nxt[u,v,w] = nxt.get((u,v,w),0)+count
                    u,v,w = u+i,v+j,w+k
            dp = nxt
        for triple,count in dp.items():
            q = min(triple)
            if q<=14 and max(triple)<=q+1:
                values[sum(triple)-3*q,q] += count*multiplicity
    rows = certificate['newton']
    if type(rows)!=list or len(rows)!=6:
        return False
    for i,row in enumerate(rows):
        if type(row)!=list or len(row)!=3:
            return False
        r,b,diffs = row
        if type(r)!=int or type(b)!=int or (r,b)!=(i//2,i%2+1):
            return False
        if type(diffs)!=list or len(diffs)!=7 or any(type(z)!=int for z in diffs):
            return False
        for m in range(7):
            if sum(c*comb(m,j) for j,c in enumerate(diffs)) != values[r,b+2*m]:
                return False
    return True


if __name__ == '__main__':
    data = json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates/d3.json').read_text())
    if not verify(data):
        sys.exit('REJECT: 3-D scheme certificate')
    print('PASS: compressed scheme count and all six polynomials')
