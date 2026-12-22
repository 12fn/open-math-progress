"""Referee code: grow each Archimedean tiling from its vertex word alone (regular
unit polygons, integer-degree directions, backtracking), then match it dart by dart
against the author's atlas. Shares no code with the author's scripts."""
import math,json,sys
from collections import deque
sys.setrecursionlimit(20000)
WORDS=dict(tdT=(3,12,12),tS=(4,8,8),tmT=(4,6,12),dT=(6,6,6),mT=(3,6,3,6),mmT=(3,4,6,4),
 S=(4,4,4,4),E=(3,3,3,4,4),Q=(3,3,4,3,4),H=(3,3,3,3,6),T=(3,)*6)
def ang(p): 
    a=180*(p-2); assert a%p==0; return a//p
def key(P): return (round(P[0]*1000),round(P[1]*1000))
def rots(w):
    return {tuple(u[i:]+u[:i]) for u in (w,w[::-1]) for i in range(len(w))}
def arrangements(w,sect):
    d0=min(sect) if sect else 0
    out=set()
    for r in rots(w):
        d=d0;a={}
        for p in r: a[d%360]=p; d+=ang(p)
        if all(a.get(k)==v for k,v in sect.items()): out.add(tuple(sorted(a.items())))
    return sorted(out)
def polygon(P,d,p):
    pts=[]
    for _ in range(p):
        pts.append((P,d%360)); P=(P[0]+math.cos(math.radians(d)),P[1]+math.sin(math.radians(d))); d+=180-ang(p)
    return pts    # at each corner the sector starts at direction d (ccw face)
def grow(w,R):
    pos={key((0.,0.)):(0.,0.)}; S={key((0.,0.)):{}}
    def nextv(S,pos):
        c=[(math.hypot(*pos[k]),k) for k in S if len(S[k])<len(w)]
        c=[x for x in c if x[0]<=R]
        return min(c)[1] if c else None
    stack=[(pos,S)]; steps=0
    while stack:
        pos,S=stack.pop(); steps+=1
        k=nextv(S,pos)
        if k is None: return pos,S,steps
        for arr in arrangements(w,S[k]):
            p2=dict(pos); S2={a:dict(b) for a,b in S.items()}; ok=True
            for d,p in arr:
                if d in S2[k]: continue
                for P,dd in polygon(p2[k],d,p):
                    q=key(P)
                    # merge rounding neighbours
                    for dx in (-1,0,1):
                        for dy in (-1,0,1):
                            if (q[0]+dx,q[1]+dy) in S2: q=(q[0]+dx,q[1]+dy)
                    p2.setdefault(q,P); s=S2.setdefault(q,{})
                    if s.get(dd,p)!=p: ok=False;break
                    s[dd]=p
                    if not arrangements(w,s): ok=False;break
                if not ok:break
            if ok: stack.append((p2,S2))
    raise RuntimeError('no tiling')
def mymap(w,R):
    pos,S,steps=grow(w,R)
    full={k for k in S if len(S[k])==len(w)}
    def step(k,d):
        P=(pos[k][0]+math.cos(math.radians(d)),pos[k][1]+math.sin(math.radians(d)));q=key(P)
        for dx in (-1,0,1):
            for dy in (-1,0,1):
                if (q[0]+dx,q[1]+dy) in S: return (q[0]+dx,q[1]+dy)
        return None
    rot={k:[step(k,d) for d in sorted(S[k])] for k in full}
    return rot,steps
def atlas_rot(fs):
    n=1+max(v[0] for f in fs for v in f); nxt=[{} for _ in range(n)]
    for f in fs:
        for i,(v,x,y) in enumerate(f):
            a=f[i-1];b=f[(i+1)%len(f)]
            nxt[v][(b[0],b[1]-x,b[2]-y)]=(a[0],a[1]-x,a[2]-y)
    out=[]
    for L in nxt:
        s=min(L);r=[]
        while s not in r: r.append(s); s=L[s]
        assert len(r)==len(L); out.append(r)
    return out
def match(rot,A,root):
    """Extend a dart map from my patch to the author's lift; must be consistent."""
    good=0;types=set();best=0
    for refl in (1,-1):
      for v0 in range(len(A)):
        for s in range(len(A[v0])):
            img={root:((v0,0,0),s)};q=deque([root]);ok=True;seenimg={(v0,0,0):root}
            while q and ok:
                k=q.popleft()
                if k not in rot: continue
                (v,x,y),s0=img[k];r=rot[k];n=len(r)
                if n!=len(A[v]):ok=False;break
                for i,u in enumerate(r):
                    a,dx,dy=A[v][(s0+refl*i)%n];t=(a,x+dx,y+dy)
                    if u not in rot: continue
                    # dart back
                    back=A[a].index((v,-dx,-dy)); j=rot[u].index(k)
                    su=(back-refl*j)%len(A[a])
                    if u in img:
                        if img[u]!=(t,su): ok=False;break
                    else:
                        if seenimg.setdefault(t,u)!=u: ok=False;break
                        img[u]=(t,su);q.append(u)
            if ok: good+=1; types|={img[k][0][0] for k in img}; best=max(best,len(img))
    return good,types,best
if __name__=='__main__':
    atlas=json.load(open(sys.argv[1]))
    for n,w in WORDS.items():
        R=8 if 12 in w else 6
        rot,steps=mymap(w,R); A=atlas_rot(atlas[n])
        g,t,b=match(rot,A,(0,0))
        print(n,w,'full vertices',len(rot),'steps',steps,'consistent dart maps',g,'types covered',len(t)==len(A),'matched',b,flush=True)
        assert g>0 and len(t)==len(A)
