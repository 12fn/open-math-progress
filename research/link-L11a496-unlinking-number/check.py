#!/usr/bin/env python3
"""Standalone Python 3 certificate verifier, standard library only.

Darts +i and -i are the incoming and outgoing ends at visit i.
The rotation at a crossing never changes. The edge involution changes.
"""
from itertools import permutations, product
import json
import sys

# LinkInfo L11a496{0,0}, pd_notation_vector, transcribed columnwise
SOURCE = list(map(list, zip(
    [6,12,14,16,8,22,20,10,18,2,4],
    [1,4,8,10,16,17,12,20,21,5,14],
    [7,13,15,17,9,19,21,11,5,3,1],
    [2,3,7,9,15,18,11,19,22,6,13])))
KEYS = set('''name pd components positive white black gram leading_minors
              signature nullity mixed under_rows word mu_abs
              pairs dimension counts switch faces circles value'''.split())

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def integer_tree(v):
    return type(v) is int or (type(v) is list and all(map(integer_tree, v)))

def distinct_fields(fields):
    require(len(dict(fields)) == len(fields), 'duplicate key')
    return dict(fields)

def successor(cycle):
    return dict(zip(cycle, cycle[1:] + cycle[:1]))

def orbits(p):
    require(set(p) == set(p.values()), 'expected permutation')
    todo = set(p)
    out = []
    while todo:
        x = min(todo)
        part = []
        while x in todo:
            todo.remove(x)
            part.append(x)
            x = p[x]
        out.append(part)
    return out

def connected(twin, rot):
    if not twin:
        return True
    reached, queue = set(), [next(iter(twin))]
    while queue:
        x = queue.pop()
        if x not in reached:
            reached.add(x)
            queue.extend([rot[x], twin[x]])
    return reached == set(twin)

def det(g):
    total = 0
    for perm in permutations(range(len(g))):
        t = 1
        for i,j in enumerate(perm):
            t *= g[i][j] * (-1)**sum(k>j for k in perm[:i])
        total += t
    return total

def lattice(cert, g, k, sigma):
    p, n = cert['pairs'], cert['dimension']
    require(2*p == -sigma+k-1 and n == len(g)-sigma and (p,n)==(3,7),
            'equality parameters')
    # Enumerate in Z^7 itself, using the equalities of Theorem 6(ii)
    # only as a filter. Squares at most seven force every entry into [-2,2].
    require(g == [[4,0,-2],[0,4,-2],[-2,-2,7]], 'unexpected lattice')
    def dot(v,w):
        return sum(x*y for x,y in zip(v,w))
    short, long = [], []
    for v in product(range(-2,3), repeat=n):
        if v[:p] != v[p:2*p]:
            continue
        if dot(v,v)==4:
            short.append(v)
        if dot(v,v)==7:
            long.append(v)
    pairs = [(x,z) for z in long for x in short if dot(x,z)==-2]
    triples = [(x,y,z) for x,z in pairs for y in short
               if dot(y,z)==-2 and dot(x,y)==0]
    require(cert['counts']==list(map(len,[short,long,pairs,triples])), 'lattice census')
    require(not triples, 'embedding not excluded')

def milnor(cert,cs,vertex,over,signs):
    # Collect signed crossing numbers by pair, indexing the components
    # in PD order A,B,C. A and C have no crossings after forgetting B.
    parts = {i:k for k,c in enumerate(cs) for i in c}
    visits = [[] for j in range(12)]
    for i in parts:
        visits[vertex[i]].append(i)
    mixed = {(0,1):[],(0,2):[],(1,2):[]}
    for j in range(1,12):
        pair = tuple(sorted(parts[x] for x in visits[j]))
        if pair != (1,1):
            require(pair in mixed, 'outer self-crossing')
            mixed[pair].append(j if j in signs else -j)
    require(not mixed[0,2] and list(mixed.values())==cert['mixed'], 'mixed crossing list')
    require(all(sum(1 if j>0 else -1 for j in v)==0 for v in mixed.values()), 'linking numbers')
    # Magnus indices A=1,C=2,B=3. Include only passes of B under A or C.
    letters, order = [], []
    for x in cs[1]:
        if x in over:
            continue
        j = vertex[x]
        y, = (y for y in visits[j] if y!=x)
        if parts[y]!=1:
            order.append(j)
            letters.append((1 if j in signs else -1)*{0:1,2:2}[parts[y]])
    require(order==cert['under_rows'] and letters==cert['word'], 'meridian word')
    # Track coefficients of X, Y and XY in the noncommutative expansion.
    a=b=ab=0
    for s in letters:
        if abs(s)==1:
            a += s
        else:
            b += s//2
            ab += a*(s//2)
    require(a==b==0 and abs(ab)==cert['mu_abs']==1, 'triple invariant')

def diagram(cert):
    rows = cert['pd']
    require(cert['name']=='L11a496{0,0}' and rows==SOURCE, 'LinkInfo transcription')
    edges = list(range(1,23))
    cs = cert['components']
    require(len(cs)==3 and all(cs) and sum(cs,[])==edges, 'component intervals')
    nxt = {a:b for cyc in cs for a,b in successor(cyc).items()}
    rot, vertex, over = {}, {}, set()
    signs = []
    corners = []
    for j,(a,b,c,d) in enumerate(rows,1):
        require(nxt[a]==c and (nxt[b]==d) != (nxt[d]==b), 'PD orientation')
        if nxt[d]==b:
            signs.append(j)
            around = [a,-d,-a,d]
        else:
            around = [a,b,-a,-b]
        corners.append(around)
        over.update(around[1::2])
        rot.update(successor(around))
        vertex.update(dict.fromkeys(around,j))
    require(set(rot)==set(edges+[-i for i in edges]), 'visit coverage')
    require(signs==cert['positive'], 'crossing signs')
    milnor(cert,cs,vertex,over,signs)
    twin = {}
    for i in edges:
        twin[-i],twin[nxt[i]] = nxt[i],-i
    require(all((t in over)!=(twin[t] in over) for t in twin), 'alternation')
    require(connected(twin,rot), 'initial connectivity')
    # Turning CCW after crossing an edge. A white corner turns from
    # under to over. Its outgoing boundary dart is on the overstrand.
    faces = orbits({x:rot[twin[x]] for x in twin})
    require(len(faces)-len(twin)//2+len(rows)==2, 'Euler characteristic')
    region = {}
    for color in ('white','black'):
        prescribed = cert[color]
        require(all(prescribed) and sorted(sum(prescribed,[]))==edges, 'face partition')
        perm = {a:b for f in prescribed for a,b in successor(f).items()}
        idx = {e:i for i,f in enumerate(prescribed) for e in f}
        seen = set()
        for f in faces:
            if (f[0] in over) != (color=='white'):
                continue
            labels = [max(x,twin[x]) for x in f]  # initial edge label
            require(all(perm[a]==b for a,b in successor(labels).items()), 'face boundary')
            seen.add(idx[labels[0]])
            region.update(dict.fromkeys(f,idx[labels[0]]))
        require(len(seen)==len(prescribed), 'face count')
    m = len(cert['white'])-1
    g = [[0]*m for _ in range(m)]
    for a,b,c,d in corners:
        require(region[a]!=region[c] and region[b]!=region[d], 'nugatory crossing')
        i,j = region[b],region[d]
        v = [int(i==u)-int(j==u) for u in range(m)]
        for r in range(m):
            for s in range(m):
                g[r][s] += v[r]*v[s]
    require(g==cert['gram'], 'white Laplacian')
    minors = [det([row[:i] for row in g[:i]]) for i in range(1,m+1)]
    require(minors==cert['leading_minors'] and min(minors)>0, 'positive definiteness')
    sigma = m-len(signs)
    require(sigma==cert['signature'] and cert['nullity']==0, 'signature and nullity')
    lattice(cert,g,len(cs),sigma)
    return twin,rot,vertex,over

def movie(cert,twin,rot,vertex,over):
    switch = set(cert['switch'])
    require(len(switch)==len(cert['switch'])==4 and switch<=set(vertex.values()), 'changes')
    def high(x):
        return (x in over) != (vertex[x] in switch)
    circles = 0
    for f in cert['faces']:
        size = len(f)
        require(size in (1,2,3) and all(x in twin for x in f), 'move darts')
        require(connected(twin,rot), 'other active graph component')
        require(len({vertex[x] for x in f})==size, 'repeated vertex')
        require(all(rot[twin[x]]==y for x,y in successor(f).items()), 'not a face')
        heights = sorted(int(high(x))+int(high(twin[x])) for x in f)
        require(heights=={1:[1],2:[0,2],3:[0,1,2]}[size], 'strand heights')
        if size == 3:
            # Transpose the two visits on each side, preserving orientation.
            swap = {x:x for x in twin}
            require(len({abs(y) for x in f for y in (x,twin[x])})==6, 'triangle sides')
            for x in f:
                i,j = abs(x),abs(twin[x])
                swap[i],swap[j],swap[-i],swap[-j] = j,i,-j,-i
            twin = {swap[x]:swap[y] for x,y in twin.items()}
        else:
            erase = {vertex[x] for x in f}
            keep = {x for x in twin if vertex[x] not in erase}
            strands = orbits({x:twin[-x] for x in twin if x>0})
            circles += sum(keep.isdisjoint(c) for c in strands)
            new = {}
            for x in keep:
                y = twin[x]
                while y not in keep:
                    y = twin[-y]
                new[x] = y
            twin = new
        require(all(twin.get(y)==x and x*y<0 for x,y in twin.items()), 'splicing')
    require(not twin and circles==cert['circles']==3, 'final unlink')

def verify(cert):
    require(set(cert)==KEYS, 'fields')
    require(all(integer_tree(cert[k]) for k in KEYS-{'name'}), 'integer format')
    movie(cert,*diagram(cert))
    require(cert['value']==cert['pairs']+1==len(cert['switch']), 'endpoints')

if __name__=='__main__':
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else 'certificate.json') as fh:
            data = json.load(fh,object_pairs_hook=distinct_fields)
        verify(data)
    except (ValueError,TypeError,KeyError,IndexError,OSError) as error:
        sys.exit('REJECT: '+str(error))
    print('PASS: PD, signs, regions, Gram form, minors and lattice counts',data['counts'])
    print('PASS: linking sums zero, meridian word',data['word'],'and absolute triple invariant 1')
    print('PASS: four switches, all move disks and heights, three circles')
