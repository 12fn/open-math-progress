#!/usr/bin/env python3
"""Chartrand-Egan-Zhang, BICA 99 (2023) 133-152, Conj. 4.5: two zonal labelings of a cubic map never differ on an odd
number of vertices.  Equivalent test: over all zonal labelings (labels in {1,2}, every face sum = 0 mod 3) the number of
vertices labeled 1 has constant parity; we also record the stronger invariant (#1 - #2) mod 4.
Maps: random 3-connected cubic plane graphs grown from the tetrahedron/prisms by 'edge insertion inside a face'
(subdivide two edges of a face, join the new vertices), plus prisms. Exhaustive enumeration by DFS over vertices."""
import sys, random
def grow(faces, nv, steps, rng):
    faces=[list(f) for f in faces]
    for _ in range(steps):
        fi=rng.randrange(len(faces)); F=faces[fi]; L=len(F)
        i,j=sorted(rng.sample(range(L),2))            # edges (F[i],F[i+1]) and (F[j],F[j+1])
        a,b=nv,nv+1; nv+=2
        e1=(F[i],F[(i+1)%L]); e2=(F[j],F[(j+1)%L])
        for g in range(len(faces)):
            if g==fi: continue
            G=faces[g]
            for (u,v),new in ((e1,a),(e2,b)):
                for t in range(len(G)):
                    if G[t]==v and G[(t+1)%len(G)]==u: faces[g]=G=G[:t+1]+[new]+G[t+1:]; break
        F1=F[:i+1]+[a,b]+F[j+1:]; F2=[a]+F[i+1:j+1]+[b]
        faces[fi]=F1; faces.append(F2)
    return faces,nv
def zonal_stats(faces,nv):
    fv=[[] for _ in range(nv)]
    for k,F in enumerate(faces):
        for v in F: fv[v].append(k)
    assert all(len(x)==3 for x in fv), "not cubic"
    assert nv-3*nv//2+len(faces)==2, "Euler"
    last=[max(F) for F in faces]; s=[0]*len(faces); res={}; lab=[0]*nv
    def dfs(v,ones):
        if v==nv:
            key=((2*ones-nv)%4); res[key]=res.get(key,0)+1; return
        for l in (1,2):
            ok=True
            for k in fv[v]:
                s[k]+=l
            for k in fv[v]:
                if last[k]==v and s[k]%3: ok=False
            if ok: dfs(v+1,ones+(l==1))
            for k in fv[v]: s[k]-=l
    dfs(0,0); return res
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); trials=int(sys.argv[2]) if len(sys.argv)>2 else 300; bad=0; tot=0; multi=0
tet=[[0,1,2],[0,3,1],[1,3,2],[0,2,3]]
def prism(n): return [list(range(n)),[n+i for i in reversed(range(n))]]+[[ (i+1)%n, i, n+i, n+(i+1)%n] for i in range(n)]
tests=[(prism(n),2*n,f"prism{n}") for n in range(3,11)]
for t in range(trials):
    steps=rng.randrange(1,10); faces,nv=grow(tet,4,steps,rng); tests.append((faces,nv,f"rand{t}_n{nv}"))
for faces,nv,name in tests:
    r=zonal_stats(faces,nv); tot+=1; n=sum(r.values())
    if n>1: multi+=1
    if any(key!=0 for key in r): bad+=1; print("VIOLATION (#1-#2 not divisible by 4)",name,r,faces)
print(f"maps tested {tot}, with >=2 zonal labelings {multi}, maps violating #1-#2 = 0 mod 4: {bad}")
sys.exit(1 if bad else 0)
