"""Independent cross-check.  Does NOT import the author's check.py.
Regina: combinatorics.  SnapPy: gluing equations, identification, maximal cusp.
python-flint (Arb): Krawczyk proof of the complete structure.  mpmath: cusp size, representation, parallel."""
import json,itertools,ast,sys
import regina, snappy
from spherogram import Link
from flint import acb,arb,acb_mat,ctx
import mpmath as mp
mp.mp.dps=70; ctx.dps=80
V=range(4)
def parity(p): return (-1)**sum(p[i]>p[j] for j in V for i in range(j))
for name in ['11n_179','12n_669']:
    d=json.load(open(f'../../two-knots/{name}.json')); g=d['faces']; n=len(g); print('=====',name)
    T=regina.Triangulation3(); tet=[T.newTetrahedron() for _ in g]
    for i,row in enumerate(g):
        for f,(j,p) in enumerate(row):
            if tet[i].adjacentTetrahedron(f) is None: tet[i].join(f,tet[j],regina.Perm4(*p))
            assert tet[i].adjacentTetrahedron(f).index()==j and [tet[i].adjacentGluing(f)[k] for k in V]==p
    v=T.vertex(0)
    print('regina: valid',T.isValid(),'orientable',T.isOrientable(),'connected',T.isConnected(),'V,E',T.countVertices(),T.countEdges(),
          'ideal',T.isIdeal(),'link chi',v.linkEulerChar(),'link orientable',v.isLinkOrientable(),'H1',T.homology())
    M=snappy.Manifold(T.isoSig()); E=Link([tuple(x) for x in d['pd']]).exterior()
    print('snappy: vol',M.volume(),'solution',M.solution_type(),'target isometric to PD exterior:',M.is_isometric_to(E))
    # -------- Arb/Krawczyk proof on the snappy gluing equations (log form)
    eq=M.gluing_equations('rect'); sh=[mp.mpc(str(complex(z).real),str(complex(z).imag)) for z in M.tetrahedra_shapes('rect')]
    Mh=snappy.ManifoldHP(M)
    G=M.gluing_equations('log')  # rows: n edges, then meridian, longitude ; entries for log z, log 1/(1-z), log (z-1)/z
    rows=[[int(x) for x in G[k]] for k in range(G.shape[0])] if hasattr(G,'shape') else [list(map(int,r)) for r in G]
    pi_i=acb(0,arb.pi())
    def F(z,row,t):
        s=acb(0)
        for i,x in enumerate(z):
            s+=row[3*i]*x.log()-row[3*i+1]*(1-x).log()+row[3*i+2]*(1-1/x).log()
        return s-2*pi_i*t
    def J(z,row): return [row[3*i]/x+acb(row[3*i+1])/(1-x)+acb(row[3*i+2])/(x*(x-1)) for i,x in enumerate(z)]
    z=[acb(arb(str(w.real)),arb(str(w.imag))) for w in sh]
    # independent rows: choose n-1 edges + meridian
    best=None
    for drop in range(n):
        S=[rows[k] for k in range(n) if k!=drop]+[rows[n]]; t=[1]*(n-1)+[0]
        A=acb_mat([J(z,r) for r in S])
        try: A.inv(); best=(S,t); break
        except ZeroDivisionError: pass
    S,t=best
    for _ in range(8):
        z=[x.mid() for x in z]
        A=acb_mat([J(z,r) for r in S]); dz=A.inv()*acb_mat([[F(z,r,k)] for r,k in zip(S,t)])
        z=[x-dz[i,0] for i,x in enumerate(z)]
    z=[x.mid() for x in z]; r=arb('1e-60'); rad=lambda x: acb(x.real+arb(0,1)*r,x.imag+arb(0,1)*r)
    def ball(x): return acb(arb(x.real.mid(),arb('1e-60')),arb(x.imag.mid(),arb('1e-60')))
    B=acb_mat([J(z,q) for q in S]).inv(); B=acb_mat([[B[i,j].mid() for j in range(n)] for i in range(n)])
    Z=[ball(x) for x in z]
    I=acb_mat([[int(i==j) for j in range(n)] for i in range(n)])
    K=acb_mat([[x] for x in z])-B*acb_mat([[F(z,q,k)] for q,k in zip(S,t)])+(I-B*acb_mat([J(Z,q) for q in S]))*acb_mat([[a-b] for a,b in zip(Z,z)])
    ok=all(Z[i].real.contains_interior(K[i,0].real) and Z[i].imag.contains_interior(K[i,0].imag) for i in range(n))
    pos=all(x.imag>0 for x in Z)
    allz=all(abs(F(Z,rows[k],1)).lower()==0 or F(Z,rows[k],1).contains(0) for k in range(n))
    print('Arb: Krawczyk inclusion (complete structure, exact angle sums 2pi):',ok,' positive:',pos,' dropped edge ok:',allz)
    # -------- own development of the vertex link (mpmath), from author's shape centres
    o=[None]*n; o[0]=1; q=[0]
    for i in q:
        for j,p in g[i]:
            if o[j] is None: o[j]=-parity(p)*o[i]; q.append(j)
            assert o[j]==-parity(p)*o[i]
    zz=[mp.mpc(mp.mpf(a)/mp.mpf(10)**80,mp.mpf(b)/mp.mpf(10)**80) for a,b in d['centers']]
    # vertices of model tetrahedron: 0->inf,1->0,2->1,3->z (o=+1) or 3->0? use cross ratio directly
    def cr(i,a,b,c,e): # value of vertex e when (a,b,c)->(inf,0,1)
        P=[None,mp.mpf(0),mp.mpf(1),zz[i] if o[i]>0 else 1/zz[i]]  # vertex0=inf, 1->0, 2->1, 3->param(or reciprocal in neg. orientation)
        def diff(x,y):
            if P[x] is None: return mp.mpf(1)
            if P[y] is None: return -mp.mpf(1)
            return P[x]-P[y]
        # f(x) = (x-b)(c-a)/((x-a)(c-b)) ;  treat inf by dropping factors
        num=[(e,b),(c,a)];den=[(e,a),(c,b)]
        val=mp.mpc(1)
        for x,y in num:
            if P[x] is not None and P[y] is not None: val*=P[x]-P[y]
            elif P[x] is None: pass
            else: val*=-1
        for x,y in den:
            if P[x] is not None and P[y] is not None: val/=P[x]-P[y]
            elif P[x] is None: pass
            else: val/=-1
        return val
    def tri(i,v):
        a,b,c=[x for x in V if x!=v]
        return {a:mp.mpc(0),b:mp.mpc(1),c:cr(i,v,a,b,c)}
    X={(0,0):tri(0,0)};q=[(0,0)];hol=[]
    for i,v in q:
        for f in V:
            if f==v: continue
            j,p=g[i][f];a,b=[x for x in V if x not in(v,f)]; Y=tri(j,p[v])
            k=(X[i,v][b]-X[i,v][a])/(Y[p[b]]-Y[p[a]]); D={h:X[i,v][a]+k*(y-Y[p[a]]) for h,y in Y.items()}
            if (j,p[v]) not in X: X[j,p[v]]=D;q.append((j,p[v]))
            else:
                ds=[D[h]-X[j,p[v]][h] for h in D]; assert max(abs(x-ds[0]) for x in ds)<1e-55; hol.append(((i,v,f),ds[0]))
    H=dict(hol); m,l=H[tuple(d['m'])],H[tuple(d['l'])]
    ar=lambda x,y:(mp.conj(x)*y).imag
    A0=sum(abs(ar(t[k[1]]-t[k[0]],t[k[2]]-t[k[0]]))/2 for t in X.values() for k in [list(t)])
    print('own development: |m|',mp.nstr(abs(m),8),'covol/triangle area',mp.nstr(ar(m,l)/A0,12))
    assert all(abs(mp.nint(c)-c)<1e-50 for _,x in hol for c in [ar(m,x)/ar(m,l),ar(x,l)/ar(m,l)])
    h=mp.mpf(d['height'])/1000
    D=lambda i,v,w:[(X[i,v][k]-X[i,v][w])*(X[i,w][k]-X[i,w][v]) for k in V if k not in(v,w)]
    assert max(abs(D(i,v,w)[0]-D(i,v,w)[1]) for i in range(n) for v in V for w in V if v!=w)<1e-50
    need=max(mp.sqrt(abs(D(i,v,w)[0])) for i in range(n) for v in V for w in V if v!=w)
    def circ(t):
        a,b,c=t.values(); return abs((a-b)*(b-c)*(c-a))/(2*abs(ar(b-a,c-a)))
    R=max(map(circ,X.values()))
    print('level h',h,' least level: corner',mp.nstr(need,8),' circumradius',mp.nstr(R,8),' embedded:',h>need and h>R,' H =',mp.nstr(ar(m,l)/abs(m)/h,9))
    C=E.cusp_neighborhood(); C.set_displacement(C.stopping_displacement()); mu,la=[complex(x) for x in C.translations()]
    print('SnapPy maximal cusp H =',abs((mu.conjugate()*la).imag)/abs(mu),'-> author level/max level =',mp.nstr(abs(m)/h/abs(mu),8),'(<1 needed)')
    # -------- representation: transvections x -> x + s*det(v,x) v,   v in C^2
    pd=d['pd'];N=2*len(pd);under=sorted(p[0] for p in pd); arc=lambda x: sum(u<x for u in under)%len(pd)
    rel=[]
    for a,b,c,e in sorted(pd): rel.append((arc(b), 1 if b%N+1==e else -1)); assert arc(b)==arc(e) and arc(c)==(arc(a)+1)%len(pd)
    u=d['sign']*m; base,s1,s2=d['seed']
    vec={base:(mp.sqrt(u),mp.mpf(0))}   # matrix I + v (Jv)^T : [[1-ab... choose  M x = x + det(v,x) v
    # det(v,x)=v0 x1 - v1 x0 ; v=(sqrt u,0): (x0,x1)->(x0+u x1,x1)  ok
    for idx,(t,vv,w,k) in zip((s1,s2),d['charts']):
        r_=u/D(t,vv,w)[0]; x=X[t,vv][w]+k*m; vb=mp.sqrt(-r_); vec[idx]=(x*vb,vb)
    act=lambda v,x,s:(x[0]+s*(v[0]*x[1]-v[1]*x[0])*v[0],x[1]+s*(v[0]*x[1]-v[1]*x[0])*v[1])
    while len(vec)<len(pd):
        for a,(b,s) in enumerate(rel):
            c=(a+1)%len(pd)
            if b in vec and a in vec and c not in vec: vec[c]=act(vec[b],vec[a],s)
            if b in vec and c in vec and a not in vec: vec[a]=act(vec[b],vec[c],-s)
    err=mp.mpf(0)
    for a,(b,s) in enumerate(rel):
        y=act(vec[b],vec[a],s);w=vec[(a+1)%len(pd)]
        err=max(err,min(abs(y[0]-w[0])+abs(y[1]-w[1]),abs(y[0]+w[0])+abs(y[1]+w[1])))
    e1,e2=(mp.mpf(1),mp.mpf(0)),(mp.mpf(0),mp.mpf(1))
    for k in range(len(pd)):
        b,s=rel[(base+k)%len(pd)]; e1,e2=act(vec[b],e1,s),act(vec[b],e2,s)
    t=e2[0]/e2[1]
    print('Wirtinger residual',mp.nstr(err,3),' W lower-left',mp.nstr(abs(e1[1]),3),' l-coefficient',mp.nstr(ar(m,t)/ar(m,l),12),' m-coefficient',mp.nstr(ar(t,l)/ar(m,l),12))
    w=sum(s for _,s in rel)
    print('exponent sum of W',w,' SnapPy lon/mer',la/mu,'  (W * mu^-e)/mu =',mp.nstr(t/u-w,12),' other sign:',mp.nstr(t/u+w,12))
    # -------- state surface, own union-find
    mask=d['mask']; par=list(range(N+1))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for j,(a,b,c,e) in enumerate(pd):
        P=[(a,e),(b,c)] if mask>>j&1 else [(a,b),(c,e)]
        for x,y in P: par[f(x)]=f(y)
    circ=sorted({f(x) for x in range(1,N+1)}); id_={c:k for k,c in enumerate(circ)}
    edges=[tuple(id_[f(x)] for x in ((a,b) if not mask>>j&1 else (a,b))) if False else (id_[f(a)],id_[f(c)]) for j,(a,b,c,e) in enumerate(pd)]
    # connectivity and bipartiteness of the state graph (all bands half twisted -> orientable iff bipartite)
    col={0:0};q=[0];bip=True
    for x in q:
        for a,b in edges:
            for s,t_ in((a,b),(b,a)):
                if s==x:
                    if t_ not in col: col[t_]=1-col[x];q.append(t_)
                    elif col[t_]==col[x]: bip=False
    print('state graph: circles',len(circ),'bands',len(edges),'connected',len(col)==len(circ),'bipartite(orientable)',bip,'b1',len(edges)-len(circ)+1,'3-genus x2 =6')
