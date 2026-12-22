from core import *
from itertools import product
import random,time,math
class Gen(Fold):
    """faces with kinds Q,D,P. bit rule from geometry: at obtuse corner of P the Q and D there are on one side; at acute corner opposite rule"""
    def __init__(s,faces,kind,M=1):
        s.kind=kind;super().__init__(faces,M,kind.index('Q'))
        at=defaultdict(dict)
        for f,p in enumerate(s.P):
            for v in p: at[v].setdefault(kind[f],[]).append(f)
        s.pl=[f for f in range(len(faces)) if kind[f]=='P'];s.up={};s.dn={};s.corner={}
        for e in s.pl:
            p=s.P[e];n=len(p);ob=[]
            for i in range(n):
                a,b,c=p[i-1],p[i],p[(i+1)%n]
                dot=(a[0]-b[0])*(c[0]-b[0])+M*(a[1]-b[1])*(c[1]-b[1])
                cr=(c[0]-b[0])*(a[1]-b[1])-(c[1]-b[1])*(a[0]-b[0]);assert cr>0
                ob.append(dot<0); assert dot!=0 or None in (s.nb[e][i],s.nb[e][i-1]),"right angle"
            qs=[(i,g) for i,g in enumerate(s.nb[e]) if g is not None and kind[g]=='Q']
            ds=[(i,g) for i,g in enumerate(s.nb[e]) if g is not None and kind[g]=='D']
            assert len(qs)==2,(qs,)
            s.up[e]=[qs[0][1]];s.dn[e]=[qs[1][1]]
            s.corner[e]=[]
            for i,d in ds:
                for j in (i,(i+1)%n): # corners of this edge
                    if ob[j]:
                        ei=j if (j!=i) else j-1   # other edge at corner j
                        q=s.nb[e][ei%n]; assert kind[q]=='Q'
                        (s.up if q==qs[0][1] else s.dn)[e].append(d)
                        o=[x for x in at[p[j]].get('P',[]) if x!=e]
                        s.corner[e].append((q,d,o[0] if o else None))
    def forced(s,e,b):
        r=[(e,x) for x in s.up[e]]+[(x,e) for x in s.dn[e]]
        return r if b else [(y,x) for x,y in r]
    def order_rule(s,sg):
        def order(S):
            Ps=[f for f in S if s.kind[f]=='P']
            if not Ps: assert len(S)==1;return list(S)
            sec={}
            for e in Ps:
                for q,d,o in s.corner[e]:
                    if q in S and d in S:
                        assert o in S,"missing secondary";sec[o]=(q,d)
            pr=[e for e in Ps if e not in sec];assert 1<=len(pr)<=2
            sq=defaultdict(list)
            for o,(q,d) in sorted(sec.items()): sq[q].append((o,d))
            def grp(X):
                o=[X]
                for (f,d) in sq.get(X,[]):
                    upx=X in s.up[f]; above=(not upx) if sg[f] else upx  # f above X?
                    o=o+[f,d] if above else [d,f]+o
                return o
            def sides(e):
                a=[x for x in s.up[e] if x in S];b=[x for x in s.dn[e] if x in S]
                return (a,b) if sg[e] else (b,a)
            def gg(xs):
                qs=[x for x in xs if s.kind[x]=='Q' ]
                r=[x for x in qs if True]
                root=None
                for x in xs:
                    if x in sq: root=x
                if root is None:
                    if not xs: return []
                    assert len(xs)==1,(xs,);return list(xs)
                g=grp(root);assert set(xs)<=set(g);return g
            if len(pr)==1:
                u,d=sides(pr[0]);return gg(d)+[pr[0]]+gg(u)
            com=set(s.up[pr[0]]+s.dn[pr[0]])&set(s.up[pr[1]]+s.dn[pr[1]])&S
            assert len(com)==1;X=com.pop();o=[X];assert X not in sq
            for e in sorted(pr):
                u,d=sides(e)
                if X in d: assert d==[X];o=o+[e]+gg(u)
                else: assert u==[X];o=gg(d)+[e]+o
            return o
        return order
    def verify(s,sg):
        lt=s.check(s.order_rule(sg))
        for e in s.pl:
            for x,y in s.forced(e,sg[e]): assert (lt[(x,y)] if x<y else not lt[(y,x)]),"polarity"
    def assum(s,sg): return [s.l(x,y) for e in s.pl for x,y in s.forced(e,sg[e])]
def uniform(n,l,w,t,R):
    """(n,r) pattern. side l; pleat transverse width (units 1 for n=4, sqrt3 otherwise) w; run t. R block size. coordinates (x,y*sqrt M)"""
    l,w,t=map(F,(l,w,t))
    if n==4:
        M=1;L=l
        cs=[(i*l,j*l,[(F(a)*l/2,F(b)*l/2) for a,b in((-1,-1),(1,-1),(1,1),(-1,1))]) for i in range(R[0]) for j in range(R[1])]
        rot=lambda x,y:(-y,x)      # i*
        mult=lambda x,y:((1+w/L)*x+ t/L*y,(1+w/L)*y-t/L*x)
    else:
        M=3
        if n==3:
            Lr=l/3  # L = Lr*sqrt3
            cs=[];hq=[(-l/2,-l/6),(l/2,-l/6),(F(0),l/3)]
            for i in range(R[0]):
                for j in range(R[1]):
                    ox=i*l+j*l/2;oy=j*l/2
                    cs.append((ox+l/2,oy+l/6,hq))
                    cs.append((ox+l,oy+l/3,[(-x,-y) for x,y in hq]))
        else:
            Lr=l  # hexagon: L= sqrt3 l
            hq=[(l,F(0)),(l/2,l/2),(-l/2,l/2),(-l,F(0)),(-l/2,-l/2),(l/2,-l/2)]
            cs=[(i*l*F(3,2),j*l+i*l/2,hq) for i in range(R[0]) for j in range(R[1])]
        # multiplier 1 + w'/Lr - i t/(Lr sqrt3);  i/sqrt3*(X,Y)=(-Y, X/3)
        mult=lambda x,y:((1+w/Lr)*x+t/Lr*y,(1+w/Lr)*y-t/Lr*x/3)
    Q=[];old={};edge={}
    for idx,(x,y,off) in enumerate(cs):
        X,Y=mult(x,y);poly=[(X+a,Y+b) for a,b in off];Q.append(poly)
        for i in range(len(off)):
            v=(x+off[i][0],y+off[i][1]);u=(x+off[(i+1)%len(off)][0],y+off[(i+1)%len(off)][1])
            old.setdefault(v,[]).append((idx,i));edge[(v,u)]=(idx,i)
    faces=list(Q);kind=['Q']*len(Q)
    r={4:4,3:6,6:3}[n]
    for (v,u),(a,i) in edge.items():
        if (u,v) in edge and v<u:
            b,j=edge[(u,v)];A,B=Q[a],Q[b]
            # A side from A[i] to A[i+1]; quad outward
            m=len(A);faces.append([A[(i+1)%m],A[i],B[(j+1)%m],B[j]]);kind.append('P')
    for v,li in old.items():
        if len(li)==r:
            pts=[Q[a][i] for a,i in li];cx=sum(p[0] for p in pts)/r;cy=sum(p[1] for p in pts)/r
            pts.sort(key=lambda p:math.atan2(float(p[1]-cy),float(p[0]-cx)));faces.append(pts);kind.append('D')
    return faces,kind,M
def mixed(H,k,dx,dy,mx):
    """grid rows H[j][i] of +-1 (bottom to top). columns/rows origins; all full pleats between twists; boundary pleats rays of length mx with rectangular stubs omitted: we build an extended (padded) grid and use only faces incident"""
    k=F(k);n=len(H[0]);m=len(H);a=(k+1)/2;b=(1-k)/2
    C={}
    # positions x_i + sx(i,j), y_j + sy(i,j)
    sx=lambda i,j:sum(k*(H[q][i]+H[q+1][i])/2 for q in range(j))
    sy=lambda i,j:sum(-k*(H[j][q]+H[j][q+1])/2 for q in range(i))
    xo=[F(0)]
    for i in range(n-1): xo.append(max(xo[-1]+sx(i,j)-sx(i+1,j)+dx for j in range(m)))
    yo=[F(0)]
    for j in range(m-1): yo.append(max(yo[-1]+sy(i,j)-sy(i,j+1)+dy for i in range(n)))
    for i in range(n):
        for j in range(m): C[i,j]=(xo[i]+sx(i,j),yo[j]+sy(i,j))
    def tw(i,j):
        X,Y=C[i,j];e=H[j][i]
        E,N,W,S=(a,b),(-b,a),(-a,-b),(b,-a)
        if e<0: E,N,W,S=(a,-b),(b,a),(-a,b),(-b,-a)
        return {c:(X+p,Y+q) for c,(p,q) in zip('ENWS',(E,N,W,S))}
    # corner vertex on rect quadrant: NE rect at twist: + : E ; - : N
    faces=[];kind=[]
    for i in range(n):
        for j in range(m):
            t=tw(i,j);faces.append([t[c] for c in 'ENWS']);kind.append('D')
    c=lambda i,j,q:tw(i,j)[{'NE':'E','NW':'N','SW':'W','SE':'S'}[q] if H[j][i]>0 else {'NE':'N','NW':'W','SW':'S','SE':'E'}[q]]
    for i in range(n-1):
        for j in range(m-1):
            f=[c(i,j,'NE'),c(i+1,j,'NW'),c(i+1,j+1,'SW'),c(i,j+1,'SE')]
            assert f[0][1]==f[1][1] and f[1][0]==f[2][0] and f[2][1]==f[3][1] and f[0][0]==f[3][0],"not rect"
            faces.append(f);kind.append('Q')
    for i in range(n-1):
        for j in range(m): faces.append([c(i,j,'SE'),c(i+1,j,'SW'),c(i+1,j,'NW'),c(i,j,'NE')]);kind.append('P')
    for i in range(n):
        for j in range(m-1): faces.append([c(i,j,'NE'),c(i,j+1,'SE'),c(i,j+1,'SW'),c(i,j,'NW')]);kind.append('P')
    # keep only P with both Q neighbours: drop boundary-side Ps and Ds without 4 Ps
    K=['Q']*0;keep=[f for f in range(len(faces)) if kind[f]=='Q']
    ed=lambda f:{frozenset((faces[f][i-1],faces[f][i])) for i in range(4)}
    qe=[x for f in keep for x in ed(f)]
    pk=[f for f in range(len(faces)) if kind[f]=='P' and sum(x in qe for x in ed(f))==2]
    pe=[x for f in pk for x in ed(f)]
    dk=[f for f in range(len(faces)) if kind[f]=='D' and sum(x in pe for x in ed(f))==4]
    keep+=pk+dk
    return [faces[f] for f in keep],[kind[f] for f in keep],1
def run(name,fk,N=300,Ns=60,all_limit=12):
    t=time.time();m=Gen(*fk);nb=len(m.pl)
    ws=list(product((0,1),repeat=nb)) if nb<=all_limit else [[random.randint(0,1) for _ in range(nb)] for _ in range(N)]
    r='construction ok'
    try:
        for w in ws: m.verify(dict(zip(m.pl,w)))
    except AssertionError as e: r='CONSTRUCTION FAILS '+str(e)[:60]
    S=m.solver();W=ws if nb<=all_limit else ws[:Ns];c=sum(S.solve(m.assum(dict(zip(m.pl,w)))) for w in W)
    print(name,'bits',nb,r,f'on {len(ws)}; SAT {c}/{len(W)}',m.stats,round(time.time()-t,1),flush=True)
    return m,S
