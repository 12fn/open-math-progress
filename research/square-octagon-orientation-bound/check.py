#!/usr/bin/env python3
"""Standalone geometric and integer check. No search code or third-party packages."""
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
import sys

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def check(c):
    # Draw a 3 by 2 patch. Cell centres are four units apart. The
    # combinatorics are unchanged by shrinking the truncation distance.
    points = {}
    for x,y in product(range(3),range(2)):
        for name,dx,dy in [('E',1,0),('N',0,1),('W',-1,0),('S',0,-1)]:
            points[f'{name}{x}{y}'] = (4*x+dx,4*y+dy)
    groups = [{p for p in points if p[1:] == '10'}]
    for k in (0,4):
        groups.append({p for p,(x,y) in points.items() if k <= x <= k+4 and 0 <= y <= 4})
    rings = c['faces']
    require(len(rings)==len(groups), 'wrong face list')
    incidence = defaultdict(list)
    for ring,group in zip(rings,groups):
        require(len(ring)==len(group) and set(ring)==group, 'wrong ports')
        for a,b in zip(ring,ring[1:]+ring[:1]):
            x,y = points[a]
            u,v = points[b]
            # Edges in this drawing are the within-cell diagonals of
            # squared length 2 and nearest external links of length 2.
            d = (x-u)**2+(y-v)**2
            require(d == (2 if a[1:]==b[1:] else 4), 'nonedge')
            for p in group-{a,b}:
                i,j = points[p]
                require((u-x)*(j-y) > (v-y)*(i-x), 'not a counterclockwise side')
            incidence[frozenset([a,b])].append((a,b))
    outside = {}
    shared = 0
    for arcs in incidence.values():
        if len(arcs)==1:
            a,b = arcs[0]
            require(a not in outside, 'branching perimeter')
            outside[a] = b
        else:
            require(len(arcs)==2 and arcs[0]==arcs[1][::-1], 'bad cancellation')
            shared += 1
    start = v = next(iter(outside))
    for _ in range(len(outside)):
        v = outside.pop(v)
    require(v == start and not outside, 'perimeter is not one cycle')
    perimeter = len(incidence)-shared
    require([len(g) for g in groups]==[4,8,8], 'face sizes')
    triples = list(product(*(range(1,len(g)) for g in groups)))
    forbidden = [list(t) for t in triples if not 0 < sum(t)-shared < perimeter]
    pad = c['pad']
    require(pad == 4 and all(pad not in t[1:] for t in forbidden), 'bad padding')
    budget = len(triples)-len(forbidden)
    pair = budget*(len(groups[0])-1)
    target = (len(groups[0])-1)*(len(groups[1])-1)
    expected = dict(faces=rings, shared=shared, perimeter=perimeter, forbidden=forbidden,
                    pad=4, triple_budget=budget, pair_budget=pair,
                    vertices_per_pair=2*len(groups[0]), comparison_fourth_power=target)
    require(json.dumps(c,sort_keys=True)==json.dumps(expected,sort_keys=True), 'certificate mismatch')
    require((len(groups[0])-1)**2 <= pair < target**2, 'power comparison')
    # Optional decimal localization of the proved upper bound.
    require(2137032648**8 < pair*10**72 < 2137032649**8, 'eighth root interval')

if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    check(json.loads(path.read_text()))
    print('PASS: geometric cancellation, record exclusions, padding, counts, strict comparison')
