#!/usr/bin/env python3
"""Stand-alone verifier. No imports from the producer. Python 3 standard library."""
import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path
from zlib import decompress

def require(condition, message):
    if not condition:
        raise ValueError(message)

# Oriented face order in the serialization convention. Zero and eleven are poles.
FACES = (
 (0,1,2), (2,1,6), (2,6,7), (11,7,6),
 (0,2,3), (3,2,7), (3,7,8), (11,8,7),
 (0,3,4), (4,3,8), (4,8,9), (11,9,8),
 (0,4,5), (5,4,9), (5,9,10), (11,10,9),
 (0,5,1), (1,5,10), (1,10,6), (11,6,10))
FIND = {frozenset(t):k for k,t in enumerate(FACES)}
THIRD = {(a,b):c for t in FACES for a,b,c in (t, t[1:]+t[:1], t[2:]+t[:2])}

def key(a,b,c,wa,wb,wc):
    """Sparse global barycentrics. Zero weights carry no label."""
    return tuple(sorted((x,w) for x,w in [(a,wa),(b,wb),(c,wc)] if w))

def mesh(i,j):
    N=i*i+i*j+j*j
    # Each unfolding is a closed rhombus with corners 0,P,Q,P+Q.
    # Collect unit triangles by their three GLOBAL nodes, even on the seams.
    cells={}
    for (b,c),a in THIRD.items():
        if b>c:
            continue
        d=THIRD[c,b]
        grid={}
        for x in range(-j,i+1):
            for y in range(i+2*j+1):
                # Cramer's rule for P=(i,j), Q=(-j,i+j).
                u=x*(i+j)+y*j
                v=y*i-x*j
                if not (0<=u<=N and 0<=v<=N):
                    continue
                node=(key(a,b,c,N-u-v,u,v) if u+v<=N
                      else key(d,c,b,u+v-N,N-u,N-v))
                grid[x,y]=(node,u,v)
        for x,y in grid:
            for sign in (-1,1):
                p=(x+sign,y)
                q=(x,y+sign)
                if p not in grid or q not in grid:
                    continue
                atom=tuple(sorted((grid[x,y][0],grid[p][0],grid[q][0])))
                U=grid[x,y][1]+grid[p][1]+grid[q][1]
                V=grid[x,y][2]+grid[p][2]+grid[q][2]
                # Index by barycentrics of centroid for reading the certificate.
                if U+V<3*N or (U+V==3*N and U>V):
                    weights={a:3*N-U-V,b:U,c:V}
                else:
                    weights={d:U+V-3*N,c:3*N-U,b:3*N-V}
                k=FIND[frozenset(weights)]
                name=(k,)+tuple(weights[t] for t in FACES[k])
                require(cells.setdefault(atom,name)==name, 'inconsistent centroid')
    require(len(cells)==len(set(cells.values()))==20*N,'atom count or collision')
    atoms=sorted(cells,key=cells.get)
    links=defaultdict(list)
    stars=defaultdict(list)
    for t,T in enumerate(atoms):
        for side in itertools.combinations(T,2):
            links[side].append(t)
        for v in T:
            stars[v].append(t)
    require(len(links)==30*N and len(stars)==10*N+2,'mesh sizes')
    adj=[set() for _ in atoms]
    for ts in links.values():
        require(len(ts)==2,'mesh boundary')
        s,t=ts
        adj[s].add(t)
        adj[t].add(s)
    require(all(len(nei)==3 for nei in adj),'not simple cubic')
    # Around each mesh node check a simple face circuit in the dual.
    for v,ts in stars.items():
        require(len(ts)==(5 if len(v)==1 else 6),'face size')
        left=set(ts)
        stack=[ts[0]]
        while stack:
            t=stack.pop()
            if t in left:
                left.remove(t)
                ns=adj[t].intersection(ts)
                require(len(ns)==2,'bad face')
                stack.extend(ns)
        require(not left,'split star')
    require({v for v in stars if len(v)==1}=={((k,N),) for k in range(12)},'pentagons')
    return atoms,adj

def symmetries(atoms):
    """Generate permutations of corner labels by oriented face propagation.
    Verify the induced permutations on unit triangles. Shared edges are preserved
    because incidence is by node pairs and the node map is injective."""
    index={a:k for k,a in enumerate(atoms)}
    for (a,b),c in THIRD.items():
        perm={0:a,1:b,2:c}
        while len(perm)<12:
            old=len(perm)
            for (s,t),u in THIRD.items():
                if s in perm and t in perm:
                    v=THIRD[perm[s],perm[t]]
                    require(perm.setdefault(u,v)==v, 'rotation conflict')
            require(len(perm)>old,'rotation stuck')
        require(set(perm.values())==set(range(12)), 'missing corner')
        def move(v):
            return tuple(sorted((perm[t],w) for t,w in v))
        nodes={v:move(v) for T in atoms for v in T}
        yield [index[tuple(sorted(nodes[v] for v in T))] for T in atoms]

def verify(data,i,j):
    require(type(data)==dict and set(data)=={'ij','diameter','rows'},'format')
    require(data['ij']==[i,j] and all(type(v)==int for v in data['ij']),'indices')
    D=data['diameter']
    require(type(D)==int and D>=0,'value')
    N=i*i+i*j+j*j
    atoms,adj=mesh(i,j)
    perms=list(symmetries(atoms))
    covered=set()
    pent={t for t,T in enumerate(atoms) if any(len(v)==1 for v in T)}
    require(len(pent)==60,'pentagon incidence')
    peak=one=both=-1
    far=None
    rows=data['rows']
    require(type(rows)==list,'rows')
    for pair in rows:
        require(type(pair)==list and len(pair)==2,'row format')
        s,code=pair
        require(type(s)==int and 0<=s<N and s not in covered,'source')
        require(type(code)==str,'labels')
        dist=bytes.fromhex(code)
        require(len(dist)==20*N and dist[s]==0,'size or root')
        for t,ns in enumerate(adj):
            lo=min(dist[v] for v in ns)
            require(dist[t]==lo+1 if t!=s else lo==1, 'distance equation')
        if s in pent:
            one=max(one,max(dist))
            both=max(both,max(dist[t] for t in pent))
        if max(dist)>peak:
            peak=max(dist)
            far=s,dist.index(peak)
        covered.update(p[s] for p in perms)
    require(len(covered)==len(atoms),'incomplete source orbits')
    require(peak==D,'wrong diameter')
    predicted=max(6*i+4*j,2*i+6*j)-1+(j==2*i)
    require(both==one==predicted,'pentagon eccentricity')
    require((D>one)==(i<j<3*i and (i,j) not in ((1,2),(2,4))),
            'pentagon extremizer pattern on sample')
    if j==i+1:
        require(D==10*i+4,'first off-diagonal')
    if (i,j)==(3,6):
        require(far==(1,700) and pent.isdisjoint(far) and D==43,'Figure 4 witness')
    return D

def load(i,j,folder='cert'):
    return json.loads(decompress((Path(folder)/f'{i}-{j}.json.z').read_bytes()))

def main():
    if len(sys.argv)>1:
        i,j=map(int,sys.argv[1:])
        require(1<=i<=j,'domain')
        print(i,j,verify(load(i,j),i,j))
        return
    D={}
    for i in range(1,6):
        for j in range(i,max(9,3*i+2)):
            D[i,j]=verify(load(i,j),i,j)
        print(f'i={i}, j={i}..{max(8,3*i+1)}:',*[D[i,j] for j in range(i,max(9,3*i+2))])
    D[2,10]=verify(load(2,10),2,10)
    print('D(2,10) =',D[2,10])
    require((D[2,6],D[1,2],D[2,10],D[1,6])==(39,14,63,37),'four constants')
    require(D[2,6]-D[1,2]!=D[2,10]-D[1,6],'cancellation')
    for i,k,h,l in [(1,2,1,2),(1,2,1,4),(1,2,1,5),(4,2,1,3)]:
        x,y=i+h,k*i+l*h
        p,q,r=D[i,k*i],D[h,l*h],D[x,y]
        require(r!=p+q+1,'no counterexample')
        print(f'({x},{y})=({i},{k*i})+({h},{l*h}): {r} != {p} + {q} + 1')
    require(D[2,7]==D[1,3]+D[1,4]+1,'alternative split')
    for i,j in [(4,7),(5,11)]:
        outcomes=[]
        for a in range(1,i//2+1):
            b=i-a
            for c in range(a,j-b+1,a):
                if (j-c)%b==0:
                    rhs=D[a,c]+D[b,j-c]+1
                    outcomes.append(rhs)
                    print(f'({i},{j})=({a},{c})+({b},{j-c}): {D[i,j]} != {rhs}')
        require(outcomes and D[i,j] not in outcomes,'successful decomposition')
    print('All checks passed.')

if __name__=='__main__':
    main()
