#!/usr/bin/env python3
"""Generate compressed trees by path insertion. Evaluate the d=3 Burnside formula."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb
from pathlib import Path
import json
from generate import code, split, coordinates


def compressed(d):
    reps = [((0,1,0),)]
    for c in range(1,d):
        maps = list(permutations(range(c+1)))
        distinct = {}
        for tree in reps:
            # The old vertex can have been suppressed inside one old edge.
            locations = [(tree,v) for v in range(len(tree)+1)]
            x = len(tree)+1
            for j,(u,v,i) in enumerate(tree):
                locations.append((tree[:j]+tree[j+1:]+((u,x,i),(x,v,i)), x))
            for t,v in locations:
                degree = sum(v in (a,b) for a,b,_ in t)
                for slots in range(1,degree+1):
                    for placement in product(range(slots), repeat=degree):
                        if len(set(placement)) != slots:
                            continue
                        for left,right in product(range(2), repeat=2):
                            steps = slots-1+left+right
                            if steps:
                                s = split(t,v,steps,(p+left for p in placement),c)
                                distinct[code(s,maps)] = s
        reps = list(distinct.values())
    return reps


def cycles(perm):
    unseen = set(range(len(perm)))
    while unseen:
        j = min(unseen)
        cycle = []
        while j in unseen:
            unseen.remove(j)
            cycle.append(j)
            j = perm[j]
        yield cycle


def symmetries(tree,d):
    vertices = coordinates(tree,d)
    widths = list(map(max,zip(*vertices)))
    lookup = {v:i for i,v in enumerate(vertices)}
    edge = {frozenset((u,v)):j for j,(u,v,_) in enumerate(tree)}
    for perm in permutations(range(d)):
        for flip in product(range(2),repeat=d):
            image = [tuple(widths[j]-v[j] if flip[j] else v[j] for j in perm)
                     for v in vertices]
            if all(v in lookup for v in image):
                vp = [lookup[v] for v in image]
                ep = [edge[frozenset((vp[a],vp[b]))] for a,b,_ in tree]
                # perm is the inverse of the action on colours. Same cycles.
                yield tuple(sorted((len(C),tuple(sorted(len(O)//len(C) for O in cycles(ep)
                                 if tree[O[0]][2] in C))) for C in cycles(perm)))


def ways(weights,a):
    # Ordered positive part lengths, weights 1 or 2.
    h = weights.count(2)
    f = weights.count(1)
    def compositions(n,k):
        if k == 0:
            return int(n==0)
        return comb(n-1,k-1) if n>=k else 0
    return sum(compositions(u,h)*compositions(a-2*u,f) for u in range(a//2+1))


def fixed(signature,q,r):
    result = 0
    for bits in product(range(2),repeat=len(signature)):
        if sum(b*t for b,(t,w) in zip(bits,signature)) == r:
            contribution = 1
            for b,(t,w) in zip(bits,signature):
                contribution *= ways(w,q+b)
            result += contribution
    return result


def evaluate(d):
    reps = compressed(d)
    inventory = Counter()
    for tree in reps:
        group = list(symmetries(tree,d))
        for g in group:
            inventory[g] += Fraction(1,len(group))
    print('compressed trees',len(reps))
    rows = []
    for r in range(d):
        for base in (1,2):
            values = [sum(freq*fixed(g,base+2*m,r) for g,freq in inventory.items())
                      for m in range(3*d-2)]
            assert all(x.denominator==1 for x in values)
            diff = []
            while values:
                diff.append(int(values[0]))
                values = [b-a for a,b in zip(values,values[1:])]
            rows.append([r,base,diff])
            print(rows[-1])
    return {'schemes':len(reps),'newton':rows}


if __name__ == '__main__':
    Path('certificates/d3.json').write_text(json.dumps(evaluate(3),indent=1)+'\n')
