"""Convert the last successful annealer output to exact certificates."""
import itertools as it
import json
import math
import sys
import random
from collections import defaultdict
from pathlib import Path


PARENTS = {'comb':[0,0,1,1,3,3,5,5],
           'fork':[0,0,1,1,3,3,4,4],
           'split':[0,0,1,1,2,2,3,3]}


def columns(name):
    s = set()
    for b in it.product(range(2), repeat=9):
        a = [0]*4
        for i,j in enumerate(PARENTS[name]):
            a[b[j]*2+b[i+1]] += 1
        s.add(tuple(a))
    return sorted(s, key=lambda a: (a[0]+a[1],a[0],a[2]))


def compresses(n, rules, repeats):
    rng = random.Random(42)
    for _ in range(repeats):
        x = [0]*n
        for _ in range(10000):
            f = 0
            rng.shuffle(rules)
            for u,b,i,j in rules:
                if x[i]+x[j] <= x[u]+x[b]:
                    x[i] += 1
                    x[j] += 1
                    x[u] -= 1
                    x[b] -= 1
                    f += 1
            if not f:
                break
        assert f == 0
        yield [1+i-min(x) for i in x]


def cliques(g, sel=(), avail=None):
    if avail is None:
        avail = set(range(len(g)))
    if not set.intersection(set(range(len(g))),*(g[i] for i in sel))-set(sel):
        yield tuple(sorted(sel))
    while avail:
        i = avail.pop()
        yield from cliques(g,sel+(i,),avail & g[i])


def det(m):
    if len(m)==2:
        return m[0][0]*m[1][1]-m[1][0]*m[0][1]
    return sum((-1)**i*x*det([a[:i]+a[i+1:] for a in m[1:]])
               for i,x in enumerate(m[0]))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def primitive(p):
    d = math.gcd(*p) or 1
    return [x//d for x in p]


def null(m):
    n = len(m)
    return primitive([(-1)**i*det([a[:i]+a[i+1:] for a in m]) for i in range(n+1)])


def count(cs,B):
    cap = sum(cs[i] for i in B)
    if not cap:return 1
    cs = [x for x in cs if 0<x<=cap]
    if min(cs)<=0 or cap//min(cs)+len(cs)>=115:return 10**10
    # Use the gcd to shrink the dynamic programming table
    d = math.gcd(*cs)
    cap //= d
    ways = [1]+[0]*cap
    for c in cs:
        c//=d
        for t in range(c,cap+1):
            ways[t]+=ways[t-c]
    return sum(ways)

def choices(v,g,weights,fixed_scale):
    # Use columns (1, k, a_00, a_10), where 2k is the number of
    # edges from parents in state zero. Compute lower facet normals
    # of this configuration lifted by the weights.
    v = [(1,(a+b)//2,a,c) for a,b,c,d in v]
    mc = sorted(cliques(g))
    bounds = []
    for u in it.combinations(v,3):
        h = null(u)
        s = [dot(h,x) for x in v]
        if min(s)==0<max(s) or min(s)<0==max(s):
            if max(s)==0:
                h = [-x for x in h]
            if h not in bounds:
                bounds.append(h)
    for w in weights:
        facets = {}
        for c in mc:
            f = tuple(i for i in c if i in g[i])
            if len(f)==4:
                h = null([v[i]+(w[i],) for i in f])
                facets[f] = h if h[-1]>0 else [-x for x in h]
        charts = []
        counts = []
        for c in mc:
            f = [i for i in c if i in g[i]]
            b = [i for i in c if i not in f]
            hs = [h for q,h in facets.items() if set(f)<=set(q)]
            bs = [h+[0] for h in bounds if all(dot(h,v[i])==0 for i in f)]
            h = [sum(j) for j in zip(*hs)]
            k = [sum(j) for j in zip(*bs)] if bs else [0]*5
            init = [dot(h,x)+h[-1]*y for x,y in zip(v,w)]
            inc = [dot(k,x) for x in v]
            def trials(u):return count([x+u*y for x,y in zip(init,inc)],b)
            scales = [17] if fixed_scale else [1,4,8,17,32,64,128]
            z,u = min((trials(u),u) for u in (scales if bs else [0]))
            # Convert k and the constant back to four counts using sum = 8.
            r,t,x,y,m = [a+u*j for a,j in zip(h,k)]
            charts.append([f,b,primitive([r+4*t+8*x,r+4*t,r+8*y,r,8*m])])
            counts.append(z)
        yield sum(counts),max(counts),w,charts

def make(name):
    v = columns(name)
    n = len(v)
    last = Path('discovery',name+'.txt').read_text().splitlines()[-1].split()
    assert last[0]=='0:'
    w = list(map(int,last[1:]))
    groups = defaultdict(list)
    for i,j in it.combinations_with_replacement(range(n),2):
        groups[tuple(map(sum,zip(v[i],v[j])))].append((i,j))
    g = [set() for _ in v]
    rules = []
    for p in groups.values():
        u,b = min(p,key=lambda ij:w[ij[0]]+w[ij[1]])
        g[u].add(b)
        g[b].add(u)
        rules.extend((u,b,i,j) for i,j in p if (i,j)!=(u,b))
    # The comb already gave a small certificate when minimizing the
    # largest weight. Otherwise prefer small enumeration counts.
    comb = name == 'comb'
    candidates = compresses(n,rules,10 if comb else 15)
    if comb:
        candidates = [min(candidates,key=max)]
    _,_,w,charts = min(choices(v,g,candidates,comb),key=lambda r:r[0]+5*r[1])
    obj = dict(columns=[[*a,b] for a,b in zip(v,w)],
               reductions=sorted([i,j,u,b] for u,b,i,j in rules),
               charts=charts)
    output = ',\n'.join('  "'+k+'": [\n    '+',\n    '.join(map(json.dumps,a))+'\n  ]'
                        for k,a in obj.items())
    path = Path('certificates',name+'.json')
    content = '{\n'+output+'\n}\n'
    if '--check' in sys.argv:
        if path.read_text() != content:
            raise SystemExit(f'{path} differs')
        print(path, 'reproduced')
    else:
        path.write_text(content)


if __name__=='__main__':
    for name in PARENTS:
        make(name)
