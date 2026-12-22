"""Standalone verifier. Only Python 3 standard library. No floating point."""
from pathlib import Path
from collections import Counter, defaultdict
from bisect import bisect_right
import json,sys

def require(test,reason):
    if not test:
        raise ValueError(reason)

def connected(adj):
    seen=set()
    stack=[next(iter(adj))]
    while stack:
        u=stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(adj[u]-seen)
    return len(seen)==len(adj)

def graph(rows,h):
    cells=set()
    for x,l,r in rows:
        require(all(type(i)==int for i in (x,l,r)) and 0<=r-l<h, 'invalid row')
        for y in range(l,r+1):
            require((x,y) not in cells,'repeated cell')
            cells.add((x,y))
    require(len(cells)==h,'cell count')
    # Each honeycomb vertex is the triple of lattice sites incident to it.
    dirs=((0,1),(-1,1),(-1,0),(0,-1),(1,-1),(1,0))
    dual={v:set() for v in cells}
    mult=Counter()
    for v in cells:
        x,y=v
        nn=[(x+i,y+j) for i,j in dirs]
        dual[v].update(w for w in nn if w in cells)
        vs=[tuple(sorted((v,nn[j-1],nn[j]))) for j in range(6)]
        for j in range(6):
            mult[tuple(sorted((vs[j-1],vs[j])))]+=1
    require(connected(dual),'disconnected faces')
    deg=Counter()
    outer=defaultdict(set)
    for (a,b),m in mult.items():
        require(m in (1,2),'multiplicity')
        deg.update([a,b])
        if m==1:
            outer[a].add(b)
            outer[b].add(a)
    require(len(deg)-len(mult)+h==1,'Euler / holes')
    require(connected(outer) and all(len(t)==2 for t in outer.values()),'outer cycle')
    require(set(deg.values())=={2,3},'degrees')
    counts=Counter(tuple(sorted((deg[a],deg[b]))) for a,b in mult)
    b=sum(m==1 and deg[a]==deg[z]==3 for (a,z),m in mult.items())
    ni=sum(v not in outer for v in deg)
    require(2*ni+len(outer)==4*h+2,'interior identity')
    return ni,b,tuple(counts[i,j] for i,j in ((2,2),(2,3),(3,3)))

def capacity(h,s):
    # Independent three-span upper check. In sorted a,b,c, discard the
    # shortest diagonals in the a by b rectangle, retaining c of them.
    hits=[]
    for a in range(1,s//3+1):
        for b in range(a,(s-a)//2+1):
            if a*b<h: continue
            sizes=sorted(min(i+1,a,b,a+b-1-i) for i in range(a+b-1))
            t=0
            for c,z in enumerate(reversed(sizes),1):
                t+=z
                if t>=h and c>=b and a+b+c<=s:
                    hits.append((a,b,c,t))
    require(hits and all(t==h and a+b+c==s for a,b,c,t in hits),'capacity')
    if h==10981:
        require(hits==[(121,121,121,10981)],'regular spans')
    print('full boxes',h,hits)

def verify_cuts(data):
    # Match the stated half-planes directly, independent of graph counts.
    def sites(key,shift=0):
        return {(x-shift,y-shift) for x,l,r in data[key] for y in range(l,r+1)}
    def regular(r):
        return {(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if abs(x+y)<=r}
    require(sites('10981')==regular(60),'radius 60')
    extended=regular(60) | {(61,y) for y in range(-60,0)}
    require(sites('extended')=={(x,y) for x,y in extended if
        min(120+x-y,120+2*x+y,120+x+2*y,121-x+y,121-2*x-y,120-x-2*y)>=4},'six cuts')
    require(sites('first',51)=={(x,y) for x,y in regular(51) if
        max(x-y,2*x+y,x+2*y,y-x)<=98 and min(2*x+y,x+2*y)>=-99},'first cuts')
    require(sites('7905')=={(x,y) for x in range(102) for y in range(103)
        if 50<=x+y<=152},'first box')

def patches(file):
    data=json.loads(file.read_text())
    keys=set(map(str,range(2,25))) | {'7905','first','10981','extended'}
    require(set(data)==keys,'certificate names')
    for h in range(2,25):
        s=1
        while s*s<12*h-3: s+=1
        ni,b,_=graph(data[str(h)],h)
        require(ni==2*h+1-s and b==(s*s+3)//12-h,'small case '+str(h))
    for h,s,key,w in [(7905,308,'first',22),(10981,363,'extended',24)]:
        capacity(h,s)
        ni,b,c=graph(data[str(h)],h)
        nj,k,g=graph(data[key],h)
        print(h,'(interiors, bays, m22 m23 m33)',(ni,b,c),(nj,k,g))
        require((ni,b,nj,k)==(2*h+1-s,0,2*h-s,w),'invariants')
        # actual SO change u sqrt(2) - v sqrt(13)
        u=2*(g[0]-c[0])+3*(g[2]-c[2])
        v=c[1]-g[1]
        require(u>0 and v>0 and 2*u*u<13*v*v,'SO sign')
        print('SO change',u,'sqrt(2) -',v,'sqrt(13)')

    verify_cuts(data)

def better(d,b,t,c):
    # b - (11+2 sqrt(26)) d > c - (11+2 sqrt(26)) t
    x=b-c-11*(d-t)
    y=2*(d-t)
    if y>=0: return x>0 and x*x>26*y*y
    return x>=0 or x*x<26*y*y

def levels(file):
    # Invert discrete cost by cumulative marginal increments.
    costs=[0]
    while costs[-1]<300000:
        costs.append(costs[-1]+(len(costs)+5)//6)
    def score_b(s,h):
        return bisect_right(costs,(s*s+3)//12-h)-1
    for j,cost in enumerate(costs):
        require(cost==(j*j+6*j+11)//12,'triangular rounding')
    for j,cost in [(2,2),(22,52),(23,56),(48,216),(49,225),(50,234),(70,444),(71,456),(72,468)]:
        require(costs[j]==cost,'transition costs')
    for t,cap in [(308,7905),(309,7957),(310,8008),(363,10981),(364,11041),
                  (1383,159391),(1384,159621)]:
        require((t*t+3)//12==cap,'transition capacity')
    h=2
    s=5
    first=last=None
    for line in file.read_text().splitlines():
        a,z,d=map(int,line.split())
        require(a==h and a<=z<=213333,'range')
        for h in range(a,z+1):
            while 12*h>s*s+3: s+=1
            require(0<=d and 220*d<s,'deficit')
            b=score_b(s+d,h)
            for j in range(1+s//100): # contains whole rigorous candidate range
                if j!=d:
                    require(better(d,b,j,score_b(s+j,h)),'incorrect winner at '+str(h))
            if h==(s*s+3)//12:
                require((d>0)==(((s+1)**2+3)//12-h>=52),'full block')
            if d==0: last=h
            elif first is None: first=h
            if h in (7905,10981):
                require(d==1 and b==(22 if h==7905 else 24),'witness level')
        h=z+1
    require(h==213334 and 213333==(1600**2+3)//12,'coverage')
    require((first,last)==(7905,159166),'endpoints')
    print('verified through',h-1,'first false',first,'last true',last)

if __name__=='__main__':
    root=Path(sys.argv[1] if len(sys.argv)>1 else 'certificates')
    patches(root/'patches.json')
    levels(root/'levels.txt')
    print('OK')
