"""Build an arithmetic refutation DAG for one weight, to be checked separately."""
from itertools import combinations, permutations, product
from math import gcd, lcm
import json
import sys

k = int(sys.argv[1])
lengths = {6: range(173,180), 7: range(163,168)}[k]
pairs = list(combinations(range(k), 2))
def edge(a,b):
    return 1 << pairs.index(tuple(sorted((a,b))))

def mask(a,b,c,d):
    return edge(a,b)|edge(a,c)|edge(b,d)|edge(c,d)

def cols(a,b):
    return [int(i==a)-int(i==b) for i in range(k)]

# One ordering per block of 2 or 4 edges. The row is x_a-x_b-x_c+x_d.
blocks = {}
for a,b,c,d in product(range(k), repeat=4):
    if a>b or a>d or b>c or a in (b,c) or d in (b,c) or (a==d and b==c):
        continue
    blocks[mask(a,b,c,d)] = (a,b,c,d)
rows = {m:[i-j for i,j in zip(cols(a,b),cols(c,d))]
        for m,(a,b,c,d) in blocks.items()}
opts = {}
for a,b in pairs[1:]:
    opts[a,b] = [mask(a,b,c,d) for c,d in product(range(k),repeat=2)
                  if a!=c and b!=d and c!=d and (a!=d or b!=c)]
actions = []
for p in permutations(range(k)):
    if max(p[:2])>1: continue
    actions.append((p,{m: mask(*(p[i] for i in q)) for m,q in blocks.items()}))

def echelon(S):
    # Integer row operations, with transformation matrix appended.
    n = len(S)
    R = [rows[e] + [int(i==j) for j in range(n)] for i,e in enumerate(S)]
    piv = []
    for j in range(k):
        l = len(piv)
        if l==n: break
        for i in range(l+1,n):
            while R[i][j]:
                f = R[l][j]//R[i][j]
                R[l] = [x-f*y for x,y in zip(R[l],R[i])]
                R[l],R[i] = R[i],R[l]
        if R[l][j]:
            if R[l][j]<0: R[l] = [-x for x in R[l]]
            piv.append(j)
    return list(zip(piv,R))

def isolate(H,n,a,b):
    r = cols(a,b) + [0]*n
    g = 1
    for j,h in H:
        if r[j]:
            d = h[j]//gcd(h[j],r[j])
            g *= d
            t = d*r[j]//h[j]
            r = [d*x-t*y for x,y in zip(r,h)]
    if any(r[:k]): return None
    return (g,a,b,[-x for x in r[k:]])

def leaf(S):
    H = echelon(S)
    todo = set(lengths)
    cls = []
    for a,b in pairs:
        z = isolate(H,len(S),a,b)
        if z is None: continue
        eliminated = {v for v in todo if gcd(v,z[0])==1}
        if eliminated:
            todo -= eliminated
            cls.append(z)
            if not todo: return ['clash',cls]
    if len(H)==k-1:
        zs = [isolate(H,len(S),i,0) for i in range(k)]
        m = lcm(*(z[0] for z in zs))
        if all(gcd(v,m)<k*(k-1)//2 for v in lengths):
            return ['small',m,[(m,i,0,[x*(m//g) for x in c]) for g,i,_,c in zs]]
    return None

proof = []
known = {}
def visit(S,covered):
    key = frozenset(S)
    if key in known: return known[key]
    rule = leaf(S)
    if not rule:
        _,a,b,ps = min((len(ps),a,b,ps) for (a,b),choices in opts.items()
                    if not (covered & edge(a,b))
                    for ps in [[m for m in choices if not (m & covered)]])
        rule = ['branch',a,b,[visit(S+[m],covered|m) for m in ps]]
    idx = len(proof)
    proof.append([[blocks[m] for m in S],rule])
    for p,f in actions:
        known.setdefault(frozenset(f[m] for m in S), (idx,p))
    return known[key]

visit([],1)
with open(f'cert/upper{k}.json','w') as out:
    out.write('[\n' + ',\n'.join(json.dumps(row,separators=(',',':')) for row in proof) + '\n]\n')
