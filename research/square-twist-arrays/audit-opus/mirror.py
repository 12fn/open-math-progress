from core import *
def pattern(xs,ys,mar,k=1):
    """raw crease segments. centers xs (left to right), ys (bottom to top) margins l,r,b,t; twist (i,j) mirrored when i+j odd.
    reference (0,0): E sends rays east and north etc."""
    k=F(k);a=(k+1)/2;b=(1-k)/2
    xl,xr,yb,yt=xs[0]-mar[0],xs[-1]+mar[1],ys[0]-mar[2],ys[-1]+mar[3]
    segs=[];verts={}
    base=[((a,b),'EN'),((-b,a),'NW'),((-a,-b),'WS'),((b,-a),'SE')]
    dirs=dict(E=(1,0),N=(0,1),W=(-1,0),S=(0,-1))
    ray=[]
    for i,x in enumerate(xs):
        for j,y in enumerate(ys):
            odd=(i+j)%2;c=[]
            for (p,q),d in base:
                if odd: p=-p;d=d.replace('E','#').replace('W','E').replace('#','W')
                v=(F(x)+p,F(y)+q);c.append(v)
                verts[v]=set(d)
            for t in range(4): segs.append((c[t],c[(t+1)%4]))
    for v,ds in verts.items():
        for d in ds:
            dx,dy=dirs[d]
            # shoot ray to nearest vertex or boundary
            best=None
            for w in verts:
                t=(w[0]-v[0])*dx+(w[1]-v[1])*dy
                if t>0 and (w[0]-v[0])*dy==(w[1]-v[1])*dx:
                    if best is None or t<best[0]: best=(t,w)
            if best:
                opp=dict(E='W',W='E',N='S',S='N')[d]
                assert opp in verts[best[1]]; e=best[1]
            else: e=dict(E=(xr,v[1]),W=(xl,v[1]),N=(v[0],yt),S=(v[0],yb))[d]
            segs.append(tuple(sorted((v,e))))
    corners=[(xl,yb),(xr,yb),(xr,yt),(xl,yt)]
    bnd=list({(p) for p in []})
    segs=list(set(segs))+[(corners[i],corners[(i+1)%4]) for i in range(4)]
    return segs
class Mirror(Fold):
    def __init__(s,xs,ys,mar,k=1):
        k=F(k);s.k=k;faces=trace(pattern(xs,ys,mar,k))
        a=(k+1)/2;m,n=len(ys),len(xs)
        assert len(faces)==m*n+(m+1)*(n+1)+m*(n+1)+n*(m+1),len(faces)
        # merge collinear boundary points: faces keep them (fine)
        # classify: D = has 4 oblique edges; P = 1..2 oblique ; Q none
        def obl(f): return sum(f[i][0]!=f[i-1][0] and f[i][1]!=f[i-1][1] for i in range(len(f)))
        s.kind=['Q' if obl(f)==0 else 'D' if obl(f)==4 else 'P' for f in faces]
        faces2=faces
        root=s.kind.index('Q')
        super().__init__(faces2,1,root)
        s.long={};s.short={};s.Ds={}
        for f,kd in enumerate(s.kind):
            if kd!='P': continue
            q=[];
            for i,g in enumerate(s.nb[f]):
                if g is None: continue
                p=s.P[f][i];r=s.P[f][(i+1)%len(s.P[f])]
                L=abs(p[0]-r[0])+abs(p[1]-r[1])
                if s.kind[g]=='Q': q.append((L,g))
                else: s.Ds.setdefault(f,[]).append(g)
            assert len(q)==2;q.sort();assert q[0][0]<q[1][0]
            s.short[f]=q[0][1];s.long[f]=q[1][1]
        s.pl=[f for f in range(len(faces)) if s.kind[f]=='P']
        s.lp=defaultdict(list)
        for e in s.pl: s.lp[s.long[e]].append(e)
        assert all(len(v)<=2 for v in s.lp.values())
        s.centers=[(F(x),F(y)) for x in xs for y in ys]
    def forced(s,e,sg):
        """list of (lower,upper)"""
        r=[(s.long[e],e),(e,s.short[e])]+[(e,d) for d in s.Ds[e]]
        return r if sg else [(y,x) for x,y in r]
    def verify(s,sg):
        def order(S):
            Q=[f for f in S if s.kind[f]=='Q'];
            if not Q: assert len(S)==1;return list(S)
            # owner: rectangle in S that is short side of no active pleat whose long side is active ... box owner
            sh={s.short[e] for e in S if s.kind[e]=='P' and s.long[e] in S}
            own=[q for q in Q if q not in sh]; assert len(own)==1,(own,)
            def build(X,used):
                o=[X]; 
                for e in s.lp[X]:           # fixed priority: nearest first
                    if e not in S or e in used: continue
                    B=s.short[e]
                    if B in S: g=build(B,used|{e})
                    else:
                        d=[d for d in s.Ds[e] if d in S]; assert len(d)==1; g=d
                    o = o+[e]+g if sg[e] else g+[e]+o
                return o
            return build(own[0],frozenset())
        lt=s.check(order)
        for e in s.pl:
            for x,y in s.forced(e,sg[e]):
                assert (lt[(x,y)] if x<y else not lt[(y,x)]),"polarity"
        return lt
    def solve(s,S,sg): return S.solve([s.l(x,y) for e in s.pl for x,y in s.forced(e,sg[e])])
