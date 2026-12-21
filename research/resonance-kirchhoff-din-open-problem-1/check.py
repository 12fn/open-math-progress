#!/usr/bin/env python3
"""Independent exact verifier. Python stdlib only. No producer imports."""
from pathlib import Path
import json, sys
from fractions import Fraction
from collections import Counter
from itertools import product

def require(ok, why):
    if not ok:
        raise ValueError(why)

# Affinely rescaled regular hexagonal lattice, centers along three axes
corners = [(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
def graph(centers):
    faces = [{(x+u,y+v) for u,v in corners} for x,y in centers]
    vs = sorted(set.union(*faces))
    edge = set()
    for x,y in centers:
        w = [vs.index((x+u,y+v)) for u,v in corners]
        edge.update(tuple(sorted(pair)) for pair in zip(w,w[1:]+w[:1]))
    h = len(faces)
    require(len(vs)==4*h+2 and len(edge)==5*h+1, 'size')
    require(max(Counter(v for f in faces for v in f).values())<=2,'triple incidence')
    return len(vs), sorted(edge)

def matchings(n,edge):
    # Enumerate with a minimum residual degree pivot, retaining the selected edges
    nbr = [set() for _ in range(n)]
    for i,j in edge:
        nbr[i].add(j)
        nbr[j].add(i)
    def walk(left, chosen):
        if not left:
            yield list(chosen)
            return
        u = min(left,key=lambda i: len(nbr[i]&left))
        for v in nbr[u]&left:
            chosen.append((min(u,v),max(u,v)))
            yield from walk(left-{u,v},chosen)
            chosen.pop()
    return list(walk(set(range(n)),[]))

def invert(A):
    # Fraction-free Gauss-Jordan on an integer SPD minor.
    n = len(A)
    B = [row+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    prev = 1
    for k in range(n):
        piv = B[k][k]
        require(piv>0,'nonpositive pivot')
        for i in range(n):
            if i==k: continue
            B[i] = [(piv*x-B[i][k]*y)//prev for x,y in zip(B[i],B[k])]
        prev = piv
    return prev,[r[n:] for r in B]

def verify(centers, row, witness=None):
    n,edges = graph(centers)
    mats = matchings(n,edges)
    m = len(mats)
    freq = Counter(e for mat in mats for e in mat)
    require(m==row[0] and set(freq)==set(edges),'matching count or support')
    # Ground the LAST vertex, L = integer counts Laplacian with one row/column deleted
    L = [[m*int(i==j)-freq[min(i,j),max(i,j)] for j in range(n-1)] for i in range(n-1)]
    if witness is None:
        D,B = invert(L)
    else:
        require(set(witness)=={'value','edges','D','B'}, 'chain keys')
        require(witness['edges']==[[x,y,freq[x,y]] for x,y in edges],'edge counts')
        D,B = witness['D'],witness['B']
    require(type(D)==int and D>0 and len(B)==n-1 and
            all(len(r)==n-1 and all(type(x)==int for x in r) for r in B),'inverse dimensions')
    for i,col in enumerate(zip(*B)):
        require(all(sum(x*y for x,y in zip(r,col))==D*int(i==j) for j,r in enumerate(L)),
                'inverse identity')
    # Sum the resistance form for each pair directly, with zero grounded row and column.
    total = 0
    for i in range(n-1):
        total += B[i][i]
        for j in range(i):
            total += B[i][i]+B[j][j]-B[i][j]-B[j][i]
    answer = Fraction(m*total,D)
    require(row==[m,answer.numerator,answer.denominator], 'wrong index')
    return answer

def comparisons(verified):
    # Compare every ordered pair of multisets; cancel common elements.
    smooth,extend=[],[]
    for t,x in verified.items():
        for v,y in verified.items():
            extra = list((Counter(v)-Counter(t)).elements())
            lost = list((Counter(t)-Counter(v)).elements())
            if len(lost)==1 and extra==[lost[0]+1]:
                extend.append((y-x,t,v))
            if (len(lost)==2 and sum(t)==sum(v) and
                sorted(extra)==[min(lost)+1,max(lost)-1] and max(lost)-min(lost)>=2):
                smooth.append((y-x,t,v))
    require(len(verified)==53 and len(smooth)==70 and len(extend)==95,'comparison coverage')
    for title,rows in [('smoothing',smooth),('extension',extend)]:
        gap,t,v=min(rows)
        require(gap>0,'sign in '+title)
        print(title,len(rows),'min gap',gap,'from',t,'to',v)
    require(verified[1,5,5]>verified[2,2,7],'tie comparison')
    require(verified[1,4,6]>verified[2,2,7] and verified[1,4,7]>verified[2,2,8],
            'reversed comparisons')

def main(path):
    data = json.loads((path/'stars.json').read_text())
    wanted = {(a,b,c) for a,b,c in product(range(1,13),repeat=3) if a<=b<=c and a+b+c<=12}
    require(sum(sum(t)<=8 for t in wanted)==16,'coverage')
    wanted.update([(0,0,0),(0,0,1),(0,0,2),(0,1,1)])
    verified = {}
    for row in data:
        require(len(row)==6 and all(type(x)==int for x in row),'row')
        t = tuple(row[:3])
        require(t in wanted,'unexpected/duplicate triple')
        wanted.remove(t)
        centers = [(0,0)] + [(x*k,y*k) for h,(x,y) in zip(t,[(0,2),(3,-1),(-3,-1)]) for k in range(1,h+1)]
        k = verify(centers,row[3:])
        if min(t)>0: verified[t] = k
    require(not wanted,'missing case')
    comparisons(verified)
    print('All starphene and boundary checks passed')
    records = json.loads((path/'chains.json').read_text())
    require(set(records)=={'linear','zigzag','bent'}, 'chain names')
    values = []
    for name,centers in [('linear',[(0,0),(0,2),(0,4),(0,6)]),
                         ('zigzag',[(0,0),(0,2),(-3,3),(-3,5)]),
                         ('bent',[(0,0),(0,2),(-3,3),(-6,2)])]:
        w = records[name]
        require(all(type(i)==int for i in w['value']) and
                all(type(i)==int for row in w['edges'] for i in row),'integers')
        k = verify(centers,w['value'],w)
        print(name, 'M =',w['value'][0], 'K =', k)
        values.append(k)
    require(values[2]<values[1]<values[0],'no counterexample')
    print('OK')

if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'certificates')
