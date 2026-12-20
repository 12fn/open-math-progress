#!/usr/bin/env python3
"""Standalone verification. Python standard library, exact integers throughout."""
import itertools as it
import json
from math import gcd, prod
import sys

# Independent column transcription from Sun-Chen p.3 (3), "-" = prime.
TABLE = {
    '1': [1,1,-1,-1,4,4,-4,-4,9,9,-9],
    '2': [1,2,2,1,-1,-1,7,-7,-7,7,-2],
    '3': [1,2,1,2,5,1,-2,-2,-1,-1,-5],
    '4': [1,2,3,4,-2,-3,7,-3,-4,-7,-1],
    '5': [1,-1,3,4,5,6,-3,6,-5,-4,-6],
    '6': [1,2,3,4,-3,-2,-1,8,-8,-2,-4],
    '7': [1,2,3,-3,5,-5,7,-1,-2,-5,-7],
}
Q = '1234567'
I = range(11)

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def obj(entries):
    require(len(dict(entries)) == len(entries), 'duplicate JSON member')
    return dict(entries)

def read(path):
    with open(path, encoding='utf8') as f:
        return json.load(f, object_pairs_hook=obj)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def complement(s):
    return ''.join(c for c in Q if c not in s)

def gram(local,s,scale=None):
    # Expand all computational basis coordinates. No product-of-overlaps shortcut.
    vectors = []
    for i in I:
        u = [1 if scale is None else scale[i]]
        for c in s:
            u = [x*y for x in u for y in local[c][i]]
        vectors.append(u)
    return [[dot(x,y) for y in vectors] for x in vectors]

def realization(data):
    axes = data['axes']
    require(type(axes) is list and len(axes)==7, 'axis count')
    used = []
    local = {}
    for c, a in zip(Q,axes):
        require(type(a) is dict and set(a)=={str(abs(k)) for k in TABLE[c]}, 'axis keys')
        for v in a.values():
            require(type(v) is list and len(v)==2 and all(type(u) is int and u for u in v),
                    'axis entries')
            x,y = v
            for u,w in used:
                require(x*w != y*u and x*u != -y*w, 'coincident bases')
            used.append(v)
        local[c] = []
        for k in TABLE[c]:
            x,y = a[str(abs(k))]
            local[c].append((x,y) if k>0 else (-y,x))
    g = gram(local,Q)
    for i in I:
        require(g[i][i]>0, 'zero row')
        for j in range(i):
            require(g[i][j]==0 and sum(dot(col[i],col[j])==0 for col in local.values())==1,
                    'global orthogonality')
    # All possible unions of sets of rows killed by local nonzero covectors.
    covered = {frozenset()}
    for col in local.values():
        choices = {frozenset()}
        for x,y in col:
            choices.add(frozenset(i for i in I if dot((-y,x),col[i])==0))
        covered = {s|t for s in covered for t in choices}
    require(max(map(len,covered))==10, 'cover number')
    return local

def connected(g):
    reach = {0}
    while True:
        larger = reach | {j for i in reach for j in I if g[i][j]}
        if reach == larger:
            return len(reach)==11
        reach = larger

def positive(data):
    a = realization(data)
    w = data['weights']
    require(set(w)=={''.join(s) for s in it.combinations(Q,4)},'cut coverage')
    for s,d in w.items():
        require(type(d) is list and len(d)==11 and all(type(x) is int and x>0 for x in d),
                'positive integral weights')
        g = gram(a,s,d)
        b = gram(a,complement(s))
        # Each effect specified by (mass, sparse vector). Contribution = mass * v v^T.
        # Edge masses consume both incident diagonals. Strict slack gives singletons.
        budget = [g[i][i] for i in I]
        outcomes = []
        for i,j in it.combinations(I,2):
            h = g[i][j]
            if h:
                budget[i] -= abs(h)
                budget[j] -= abs(h)
                outcomes.append((abs(h),{i:1,j:1 if h>0 else -1}))
        require(min(budget)>0,'exhausted diagonal '+s)
        outcomes.extend((budget[i],{i:1}) for i in I)
        rebuilt = [[0]*11 for _ in I]
        for mass,v in outcomes:
            for i,j in it.product(v,repeat=2):
                rebuilt[i][j] += mass*v[i]*v[j]
                require(i==j or b[i][j]==0,'incompatible outcome')
        require(rebuilt==g,'wrong Gram sum')
    g = gram(a,'1234')
    h = gram(a,"1234",w["1234"])
    require(h[0]==[225250,88722,0,0,0,0,-40128,-75680,0,0,0] and
            h[0][0]-sum(map(abs,h[0][1:]))==20720,"worked example")
    require(sum(g[i][j]!=0 for i,j in it.combinations(I,2))==18 and
            all(not (g[i][j]*g[j][k]*g[i][k]) for i,j,k in it.combinations(I,3)),
            'message bound graph')
    for n in (4,5):
        for s in it.combinations(Q,n):
            require(connected(gram(a,s)) and connected(gram(a,complement(s))),
                    'disjoint local partition')
    print('PASS  faithful UPB, 35 simultaneous Gram identities, 56 cuts connected on both sides')

def negative(data):
    a = realization(data)
    require(set(data['cycles'])=={'1234','567'},'directions')
    for s,labels in data['cycles'].items():
        require(len(labels)==len(set(labels))==4 and
                all(type(i) is int and i-1 in I for i in labels),'cycle labels')
        g = gram(a,s)
        b = gram(a,complement(s))
        deg = dict.fromkeys((i-1 for i in labels),0)
        for i,j in it.combinations(deg,2):
            if g[i][j]:
                require(b[i][j]==0 and 4*g[i][j]**2>g[i][i]*g[j][j], 'small overlap')
                deg[i]+=1
                deg[j]+=1
            else:
                require(b[i][j]!=0,'unforced zero')
        require(set(deg.values())=={2}, 'expected a four-cycle')
        require(2*sum(abs(g[i][j]) for i,j in it.combinations(deg,2)) >
                sum(g[i][i] for i in deg),'trace bound')
    print('PASS  second faithful UPB, four-cycle obstructions in both directions')

def universal(data):
    s = data['cut']
    L = data['independent']
    K = data['candidates']
    order = data['split']
    require(s=='2346' and K==[1,2,3,4] and len(L)==len(set(L))==8 and
            all(type(x) is int and x-1 in I for x in L),'rank data')
    for i,j in it.combinations(K,2):
        require(any(TABLE[c][i-1]==-TABLE[c][j-1] for c in complement(s)), 'candidate pair')
    # For each two-row block the split column is constant precisely on it
    # among the remaining rows. The two tails must be nonproportional.
    require(len(order)==3 and len(set(order))==3 and all(str(x) in s for x in order),
            'rank split')
    for k in range(4):
        i,j = L[2*k:2*k+2]
        if k<3:
            c = str(order[k])
            s = s.replace(c,'')
            t = TABLE[c][i-1]
            require(t==TABLE[c][j-1] and all(TABLE[c][h-1]!=t for h in L[2*k+2:]),
                    'rank pivot')
        require(any(TABLE[q][i-1]!=TABLE[q][j-1] for q in s),'proportional tails')
    print('PASS  parameter-independent rank and receiving-side orthogonality certificate')

def in_span(v, spanning):
    # Integer Gram-Schmidt with common factors removed. Orthogonally
    # subtract a whole direction, keeping all vectors unnormalized.
    def remove(x, u):
        p,q = dot(u,u),dot(u,x)
        residual = [p*t-q*r for t,r in zip(x,u)]
        common = gcd(*residual) or 1
        return [r//common for r in residual]
    basis = []
    for x in spanning:
        for u in basis:
            x = remove(x,u)
        if any(x):
            basis.append(x)
            v = remove(v,x)
            if not any(v):
                return True
    return not any(v)

def independent_mod(columns):
    # Elementary column operations modulo a fixed integer, with unit pivots.
    # Success implies an integer minor is nonzero, by reduction of determinants.
    m = 1000003
    basis = []
    for v in columns:
        for k,u in basis:
            x = v[k]
            v = [(a-x*b)%m for a,b in zip(v,u,strict=True)]
        k = next((j for j,x in enumerate(v) if x%m),None)
        if k is None:
            return False
        inv = pow(v[k],-1,m)
        basis.append((k,[x*inv%m for x in v]))
    return True

def augmented(a,r,allowed):
    # One vector unknown per maximal active set, and the RHS as last column.
    maximal = [t for t in allowed if not any(t < u for u in allowed)]
    dim = len(a[r])
    columns = []
    for t in maximal:
        for k in range(dim):
            col = [int(x==k) for x in range(dim)]
            for u in maximal:
                col.extend(a[j][k] if t==u else 0 for j in I if j not in u)
            columns.append(col)
    columns.append(a[r]+[0]*(len(columns[0])-dim))
    return independent_mod(columns)

def direction(data, positive_data):
    require(all(1000003%k for k in range(2,1001)), "modulus")
    local = realization(positive_data)
    require(set(data)=={''.join(s) for n in (1,2,3) for s in it.combinations(Q,n)},
            'reverse coverage')
    for s,(label,v) in data.items():
        require(type(label) is int and label-1 in I and type(v) is list and
                len(v)==2**len(s) and all(type(x) is int for x in v),'blocker format')
        r = label-1
        a = [[prod(local[c][j][k] for c,k in zip(s,bits))
              for bits in it.product((0,1), repeat=len(s))] for j in I]
        require(dot(a[r],v)!=0,'zero pairing '+s)
        b = gram(local,complement(s))
        # Enumerate all compatible sets containing r, including nonmaximal ones.
        # Each other member must first be receiver-orthogonal to r.
        potential = [i for i in I if b[i][r]==0]
        allowed = []
        for chosen in it.product((False,True),repeat=len(potential)):
            active = {r}|set(it.compress(potential,chosen))
            if all(b[i][j]==0 for i,j in it.combinations(active,2)):
                allowed.append(active)
                require(in_span(v,[a[j] for j in I if j not in active]),
                        'failed span '+s)
        require(augmented(a,r,allowed),'augmented rank '+s)
    print('PASS  augmented systems have full column rank')
    print('PASS  smaller sender excluded on all 63 cuts')

if __name__=='__main__':
    paths = sys.argv[1:] or ['certificate.json','obstruction.json','rank.json','direction.json']
    try:
        if len(paths)!=4:
            sys.exit('usage: python3 check.py [positive negative rank direction]')
        main,other,rank,reverse = map(read,paths)
        positive(main)
        negative(other)
        universal(rank)
        direction(reverse,main)
    except (ValueError,TypeError,KeyError,IndexError,OSError) as e:
        sys.exit('REJECT '+str(e))
