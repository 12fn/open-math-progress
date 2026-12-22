"""Independent exact certificate verification, Python standard library."""
from pathlib import Path
import sys

def require(condition, why):
    if not condition: raise ValueError(why)

def check(edges,n,planar=None):
    require(n>0 and n%2==1,'order')
    g=[set() for i in range(n)]
    for u,v in edges:
        require(0<=u<n and 0<=v<n and u!=v and u not in g[v],'simple')
        g[u].add(v)
        g[v].add(u)
    require(max(map(len,g))<=3,'degree')
    seen={0}
    for _ in range(n):
        seen.update(set.union(*(g[u] for u in seen)))
    require(len(seen)==n,'connected')
    # Integer row operations with exact division, pivot on any nonzero.
    m=[[int(j in g[i]) for j in range(n)]+[int(j==i) for j in range(n)] for i in range(n)]
    d=sgn=1
    for k in range(n):
        p=next((i for i in range(k,n) if m[i][k]),None)
        require(p is not None,'singular')
        if p!=k:
            m[k],m[p]=m[p],m[k]
            sgn=-sgn
        a=m[k][k]
        for i in range(n):
            if i==k: continue
            b=m[i][k]
            m[i]=[(a*x-b*y)//d for x,y in zip(m[i],m[k])]
        d=a
    # Soundness only needs these product and diagonal checks.
    require(d!=0,'zero scale')
    for j in range(n):
        require(m[j][n+j]==0,'nonzero inverse diagonal')
        for i in range(n):
            require(sum(m[k][n+j] for k in g[i])==d*(i==j),'product')
    if planar is not None:
        require(len(planar)==n and all(set(r)==g[i] and len(r)==len(g[i]) for i,r in enumerate(planar)),'rotation')
        darts={(i,j) for i in range(n) for j in g[i]}
        f=0
        while darts:
            u,v=next(iter(darts))
            while (u,v) in darts:
                darts.remove((u,v))
                r=planar[v]
                u,v=v,r[r.index(u)-1]
            f+=1
        require(n-len(edges)+f==2,'Euler')
    tri=sum(len(g[i]&g[j]) for i,j in edges)//3
    return n,len(edges),sum(len(r)==2 for r in g),sgn*d,tri

def read(path):
    return [list(map(int,s.split())) for s in Path(path).read_text().splitlines()]
if __name__=='__main__':
    for arg in sys.argv[1:]:
        path=Path(arg)
        rot=path.with_suffix('.rot')
        print(path, check(read(path),int(path.stem[3:]),read(rot) if rot.exists() else None))
