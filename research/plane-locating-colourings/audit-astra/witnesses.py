"""Read only the data and report. Construct the field by regular linear maps,
then the source's affine model. Use graph search for the locating test."""
from pathlib import Path
from itertools import product
from collections import deque, Counter, defaultdict
from math import isqrt
import re

ROOT = Path(__file__).resolve().parents[1]

def orders(N):
    prime = [True]*(N+1)
    result = {}
    for p in range(2, N+1):
        if prime[p]:
            for a in range(p+p, N+1, p):
                prime[a] = False
            d = 1
            while p**d <= N:
                result[p**d] = (p,d)
                d += 1
    return dict(sorted(result.items()))

def intervals():
    rows = {}
    for line in (ROOT/'README.md').read_text().splitlines():
        if line.startswith('|') and line[1:].lstrip()[:1].isdigit():
            numbers = re.findall(r'\|\s*(\d+)\s*\|\s*(?:\[(\d+),\s*(\d+)\]|(\d+))\s*(?=\|)',line)
            assert len(numbers) == (1 if line.endswith('|  |  |') else 2)
            for q,a,b,c in numbers:
                assert int(q) not in rows
                rows[int(q)] = int(a or c),int(b or c)
    assert rows.keys()==orders(80).keys()
    return rows

def field(p,d,f):
    q=p**d
    assert 0<f<q
    if d==1:
        return ([[ (x+y)%p for y in range(p)] for x in range(p)],
                [[ (x*y)%p for y in range(p)] for x in range(p)])
    # Coordinates in descending powers. Columns of multiplication by a are
    # a, T(a), ..., T^(d-1)(a), T the companion transformation.
    V=list(product(range(p),repeat=d))
    encode=dict(zip(V,range(q)))
    A=[[encode[tuple((a+b)%p for a,b in zip(x,y))] for y in V] for x in V]
    def T(x):
        return tuple((z-x[0]*c)%p for z,c in zip(x[1:]+(0,),V[f]))
    M=[]
    for x in V:
        cols=[x]
        while len(cols)<d:
            cols.insert(0,T(cols[0]))
        mat=list(zip(*cols))
        M.append([encode[tuple(sum(v*t for v,t in zip(r,y))%p for r in mat)] for y in V])
    # Exhaust all field axioms on the tables for nonprime orders.
    R=range(q)
    assert A[0]==M[1]==list(R)
    assert all(set(r)==set(R) for r in M[1:]+A)
    for a,b in product(R, repeat=2):
        assert A[a][b]==A[b][a] and M[a][b]==M[b][a]
        for c in R:
            assert M[M[a][b]][c]==M[a][M[b][c]]
            assert A[A[a][b]][c]==A[a][A[b][c]]
            assert M[a][A[b][c]]==A[M[a][b]][M[a][c]]
    return A,M

def graph(q,A,M):
    n=q*q+q+1
    # Lines form blocks. Include the ideal point of each parallel class.
    blocks=[[x*q+A[M[m][x]][b] for x in range(q)]+[q*q+m]
            for m,b in product(range(q),repeat=2)]
    blocks.extend(list(range(x*q,(x+1)*q))+[n-1] for x in range(q))
    blocks.append(list(range(q*q,n)))
    pencils=[[] for _ in range(n)]
    for ell,B in enumerate(blocks,n):
        for p in B:
            pencils[p].append(ell)
    g=pencils+blocks
    # Every vertex reaches the entire same side at distance 0 or 2.
    # q(q+1)=n-1 paths without immediate return, so no repeated endpoint.
    bits=[sum(1<<v for v in neighbors) for neighbors in g]
    for j,row in enumerate(g):
        assert len(row)==len(set(row))==q+1
        union=0
        for v in row:
            union |= bits[v]
        assert union==((1<<n)-1)<<(n*(j>=n))
    return g

def bfs(g,starts):
    dist=[len(g)]*len(g)
    todo=deque(starts)
    for j in todo:
        dist[j]=0
    while todo:
        j=todo.popleft()
        for x in g[j]:
            if dist[x]>dist[j]+1:
                dist[x]=dist[j]+1
                todo.append(x)
    return dist

def test(g,c,k):
    n=len(g)//2
    assert len(g)==len(c) and set(c)==set(range(k))
    mask=[sum(1<<a for a in {c[x] for x in N}) for N in g]
    assert not any(m>>a&1 for a,m in zip(c,mask))
    assert len(set(zip(c,mask)))==2*n
    D=[]
    for a in range(k):
        starts=[j for j,b in enumerate(c) if a==b]
        side={x//n for x in starts}
        d=bfs(g,starts)
        for j,v in enumerate(d):
            expected=0 if c[j]==a else 1 if mask[j]>>a&1 else 2 if j//n in side else 3
            assert v==expected
        D.append(d)
    assert len(set(zip(*D)))==2*n
    return len(set(c[:n]) & set(c[n:]))

def mutation(g,c):
    # First proper one-vertex change giving an NL collision at (0,0).
    assert c[0]==4
    for a in range(4):
        z=[a]+c[1:]
        assert set(z)==set(c)
        if a in {c[j] for j in g[0]}:
            continue
        groups=defaultdict(list)
        for j,N in enumerate(g):
            groups[z[j],tuple(sorted({z[x] for x in N}))].append(j)
        bad=[v for v in groups.values() if len(v)>1]
        if bad:
            print('q=7 point 0 changed to',a,'proper, collision groups',bad)
            assert a==3 and [57,70] in bad
            return
    assert False

def main():
    bounds=intervals()
    edges=vertices=0
    print('order k mixed |V| |E|  design/proper/NL/BFS')
    for q,(p,d) in orders(80).items():
        raw=(ROOT/'certificates'/f'{q}.txt').read_text().splitlines()
        h,P,B=[list(map(int,s.split())) for s in raw]
        number,k,f=h
        assert number==q and len(P)==len(B)==q*q+q+1
        assert bounds[q][1]==k
        if q>=7: assert k<=q
        if q>=23: assert 2*k<=q+1
        g=graph(q,*field(p,d,f))
        mixed=test(g,P+B,k)
        e=sum(map(len,g))//2
        print(q,k,mixed,len(g),e,'OK')
        edges+=e
        vertices+=len(g)
        if q==7:
            mutation(g,P+B)
    print('totals', len(bounds),'orders',vertices,'vertices',edges,'edges')

if __name__=='__main__':
    assert __debug__
    main()
