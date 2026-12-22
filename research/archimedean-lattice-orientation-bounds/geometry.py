"""Verify a torus atlas and independently check the strip inclusions."""
import json, math
from fractions import Fraction as F
from itertools import combinations
if not __debug__: raise RuntimeError("assertions required")
words=dict(tdT=(3,12,12),tS=(4,8,8),tmT=(4,6,12),dT=(6,6,6),mT=(3,6,3,6),
 mmT=(3,4,6,4),S=(4,)*4,E=(3,3,3,4,4),Q=(3,3,4,3,4),H=(3,3,3,3,6),T=(3,)*6)
keys=list(words)+['d'+s for s in words if s not in ('S','dT','T')]
def pairs(f):return zip(f,f[1:]+f[:1])
def delta(u,v):return (v[0],v[1]-u[1],v[2]-u[2])
def translate(p,x,y):return (p[0],p[1]+x,p[2]+y)
def atlas_check():
    atlas=json.load(open('atlas.json'))
    assert set(atlas)==set(words)
    for name,fig in words.items():
        fs=atlas[name]
        assert all(type(t)==int for f in fs for p in f for t in p)
        verts={v for f in fs for v,x,y in f}
        assert verts==set(range(len(verts)))
        links=[{} for v in verts]
        for a,f in enumerate(fs):
            assert len(set(map(tuple,f)))==len(f)
            for i,(u,b) in enumerate(pairs(f)):
                v,x,y=u
                assert delta(u,b) not in links[v]
                links[v][delta(u,b)]=(delta(u,f[i-1]),(a,-x,-y))
        dual=[]
        for v,L in enumerate(links):
            for u,x,y in L:assert (v,-x,-y) in links[u]
            d=[];s=min(L)
            for _ in L:
                s,face=L[s]
                assert face not in d
                d.append(face)
            assert s==min(L) and len(set(d))==len(L)
            t=tuple(len(fs[a]) for a,x,y in d)
            assert any(t==f[i:]+f[:i] for f in [fig,fig[::-1]] for i in range(len(fig)))
            assert sum(1-F(2,k) for k in t)==2
            dual.append(d)
        # trace lifts of a spanning tree, find fundamental translation vectors
        pos={0:(0,0)};gen=set()
        for _ in verts:
            for v in sorted(pos):
                for u,i,j in links[v]:
                    x,y=pos[v];p,q=pos.setdefault(u,(x+i,y+j))
                    gen.add((x+i-p,y+j-q))
        assert set(pos)==verts
        assert any(abs(a*d-b*c)==1 for (a,b),(c,d) in combinations(gen,2))
        if 'd'+name in keys:atlas['d'+name]=dual
    return atlas
def check_strip(atlas,name,mode,record):
    key,m,w,V,E,A=record
    assert (key,m)==(name,mode) and type(w)==int and w>0
    assert all(type(x)==int for x in A+sum(E,[])+sum(V,[]))
    fs=atlas[name];b=len({v for f in fs for v,x,y in f})
    n=len(V)
    assert all(0<=v<b for v,x,y in V) and len({(v,y) for v,x,y in V})==n
    assert sorted(set(A))==A and all(0<=a<n for a in A)
    assert bool(A)==(m=='L')
    adj=set()
    for f in fs:
        for u,v in pairs(f):adj.add((u[0],*delta(u,v)))
    edge=set()
    for i,j,d in E:
        assert 0<=i<n and 0<=j<n and d in (0,1) and (i!=j or d)
        assert (V[i][0],*delta(V[i],translate(V[j],d,0))) in adj
        edge.update([(i,j,d),(j,i,-d)])
    assert len(edge)==2*len(E) and any(d for i,j,d in E)
    reached={0}
    for _ in V:reached.update(j for i,j,d in edge if not d and i in reached)
    assert len(reached)==n
    if m=='U':
        idx={(v,y):(i,x)for i,(v,x,y)in enumerate(V)}
        for f in fs:
            ok=set()
            for v,x,y in V:
                if v!=f[0][0]:continue
                h=y-f[0][2]
                if any((a,j+h) not in idx for a,i,j in f):continue
                path=[]
                for a,i,j in f:
                    p,z=idx[a,j+h];path.append((p,i-z))
                if all((u,v,j-i) in edge for (u,i),(v,j) in pairs(path)):ok.add(h%w)
            assert len(ok)==w,(name,f,ok)
    else:
        assert len({(v,y%w) for v,x,y in V})==n==b*w
        for i in A:
            v,x,y=V[i]
            assert any((v,u,z,j-w-y) in adj for u,t,j in V for z in range(-5,6)),(name,i)
    return w*b
if __name__=='__main__':
    atlas=atlas_check()
    for name in keys:
        for m in 'UL':
            check_strip(atlas,name,m,json.load(open('data/'+name+m+'.json')))
    print('geometry passed')
