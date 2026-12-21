"""Supplementary checks with different arithmetic from the primary verifier."""
import json
import re
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from groups import ww, orbit

def read(path):
    return json.loads(Path(path).read_text())

def printed_polynomial(co):
    parts=[]
    for i,x in reversed(list(enumerate(co))):
        if not x:continue
        if parts and x>0:parts.append('+')
        if x!=1 or not i:parts.append(str(x))
        if i:parts.append('T')
        if i>1:parts.append('^'+str(i))
    return ''.join(parts)

def compare(table):
    # Enumerate group elements instead of closing under generators.
    labels,sizes=ww()
    rows=[r.split('|')[1:4] for r in Path('README.md').read_text().splitlines()
          if re.match(r'^\| [0-9]',r)]
    assert len(rows)==len(table)==14
    seen=[]
    for (label,decimal,g),(center,co,sets) in zip(rows,table):
        assert decimal.strip()==center
        assert g.strip().strip('$')==printed_polynomial(co)
        group=list(map(int,label.split(',')))
        assert group==sorted(sum(sets.values(),[]))
        seen.extend(group)
        for n,values in sets.items():
            assert {labels[i] for i in orbit(int(n),5)}==set(values)
    assert sorted(seen)==sorted(sizes)
    print('All table entries and full four/five-slot orbits agree.')
    base=read('base/certificates.json')
    for n in base:
        g=next(g for _,g,S in table if int(n) in sum(S.values(),[]))
        assert g==base[n]['value2']
    print('All four base polynomials agree.')

def det(M):
    if not M:return 1
    return sum((-1)**i*c*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,c in enumerate(M[0]) if c)

def walsh_square(N,w):
    # Each tangent w_i is 0, 1 or -1, so z_i = i^w_i.
    # Accumulate 16*P in four integer bins for powers of i.
    v=[0]*4
    for s in range(16):
        k=sum(w[i] for i in range(4) if s>>i&1)%4
        v[k]+=sum((-1)**(((N>>u)&1)+(s&u).bit_count()) for u in range(16))
    return Q((v[0]-v[2])**2+(v[1]-v[3])**2,256)

def matrix_tests(table):
    G=read('grams.json')
    minors=points=0
    for n,(d,g) in G.items():
        t=next(Q(-a[0],a[1]) for _,a,S in table if n in S)
        for b in (0,8):
            for mask in range(1,256):
                I=[i for i in range(8) if mask>>i&1]
                assert det([[g[b+i][j] for j in I] for i in I])>=0
                minors+=1
        # The cleared identity has degree at most two in each tangent.
        for w in product((-1,0,1),repeat=4):
            p=walsh_square(int(n),w)
            R=0
            for j in (0,1):
                a=[prod(w[i] for i in range(4) if u>>i&1) for u in range(16)
                   if u.bit_count()%2==j]
                R+=sum(g[8*j+i][k]*a[i]*a[k] for i,k in product(range(8),repeat=2))
            assert R==(t-p)*d*prod(1+x*x for x in w)
            points+=1
    print('Passed',minors,'principal minors and',points,'direct Walsh evaluations.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('keep assertions enabled')
    table=read('table.json')
    compare(table)
    matrix_tests(table)
