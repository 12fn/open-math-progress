# Referee's own construction of all convex regular-faced solids (except infinite families n>10).
# Coordinates -> convex hull -> maximal facets -> regularity check. Johnson solids: closure under gluing.
import numpy as np, itertools, json, math, networkx as nx
from scipy.spatial import ConvexHull
from scipy.optimize import fsolve, least_squares
phi=(1+5**.5)/2
def facets(V,tol=1e-6):
    """ordered maximal facets, or None if not all points are vertices"""
    h=ConvexHull(V); eqs=[]
    for e in h.equations:
        if not any(np.allclose(e,f,atol=1e-6) for f in eqs): eqs.append(e)
    F=[]
    for e in eqs:
        idx=np.where(np.abs(V@e[:3]+e[3])<tol)[0]
        c=V[idx].mean(0); a=V[idx[0]]-c; a/=np.linalg.norm(a); b=np.cross(e[:3],a)
        ang=np.arctan2((V[idx]-c)@b,(V[idx]-c)@a)
        F.append([int(i) for i in idx[np.argsort(ang)]])
    return F
def regular(V,F,tol=1e-6):
    used=set()
    for f in F:
        P=V[f]; n=len(f); used|=set(f)
        s=np.linalg.norm(P-np.roll(P,-1,0),axis=1)
        if abs(s-1).max()>tol: return False
        r=np.linalg.norm(P-P.mean(0),axis=1)
        if abs(r-1/(2*math.sin(math.pi/n))).max()>tol: return False
    return len(used)==len(V)
def dedupe(V):
    V=[np.asarray(v,float) for v in V]
    O=[]
    for v in V:
        if not any(np.linalg.norm(v-o)<1e-6 for o in O): O.append(v)
    return np.array(O)
class S:
    def __init__(s,V,name,F=None):
        s.V=np.array(V,float); s.F=facets(s.V) if F is None else F; s.ok=regular(s.V,s.F); s.name=name
        G=nx.Graph()
        for i,f in enumerate(s.F):
            G.add_node(('f',i),k=len(f))
            for v in f: G.add_node(('v',v),k=0); G.add_edge(('f',i),('v',v))
        N=[]
        c=s.V.mean(0)
        for f in s.F:
            X=s.V[f]; n=np.cross(X[1]-X[0],X[2]-X[1]); n/=np.linalg.norm(n); k=n@X[0]
            if n@c>k: n=-n; k=-k
            N.append(np.append(n,-k))
        s.P=np.array(N)
        s.G=G; s.size=tuple(sorted(map(len,s.F)))
        s.h=(s.size,nx.weisfeiler_lehman_graph_hash(G,node_attr='k',iterations=6))
def iso(a,b): return a.h==b.h and nx.is_isomorphic(a.G,b.G,node_match=lambda x,y:x['k']==y['k'])
def glue(P,fi,Q,gi,r):
    f=P.F[fi]; g=Q.F[gi]; n=len(f); A=P.V[f]; B=Q.V[g][::-1]; B=np.roll(B,r,0)
    a0=A.mean(0); b0=B.mean(0)
    def fr(X,c):
        e1=X[0]-c; e1=e1/np.linalg.norm(e1); t=X[1]-c; e2=t-(t@e1)*e1; e2/=np.linalg.norm(e2)
        return np.array([e1,e2,np.cross(e1,e2)])
    R=fr(A,a0).T@fr(B,b0)
    W=(Q.V-b0)@R.T+a0
    if (W@P.P[fi][:3]+P.P[fi][3]).max()<1e-6: # Q ended up inside: use the reflected placement
        nn=P.P[fi][:3]; W=W-2*np.outer(W@nn+P.P[fi][3],nn)
    m=W@P.P[:,:3].T+P.P[:,3]; m[:,fi]=-1
    # strict: a non-seam point of Q on a neighbouring plane of P makes coplanar adjacent faces, whose union
    # (two regular polygons sharing an edge) is never regular; so reject. Then faces are inherited.
    new=(np.abs(W@P.P[fi][:3]+P.P[fi][3])>1e-6)
    m2=m[new]; m2[:,fi]=-1
    if m.max()>1e-6 or m2.max()>-1e-6: return None
    A=[]; ids=[]
    VV=list(P.V)
    for w,nw in zip(W,new):
        if nw: ids.append(len(VV)); VV.append(w)
        else:
            dd=np.linalg.norm(P.V-w,axis=1); k=int(dd.argmin()); assert dd[k]<1e-6; ids.append(k)
    return np.array(VV),[x for t,x in enumerate(P.F) if t!=fi]+[[ids[v] for v in x] for t,x in enumerate(Q.F) if t!=gi]
def ring(n,z=0,off=0):
    r=1/(2*math.sin(math.pi/n)); return [(r*math.cos(2*math.pi*(k+off)/n),r*math.sin(2*math.pi*(k+off)/n),z) for k in range(n)]
def prism(n): return S(ring(n)+ring(n,1),f'prism{n}')
def antiprism(n):
    r=1/(2*math.sin(math.pi/n)); d=2*r*math.sin(math.pi/2/n); return S(ring(n)+ring(n,math.sqrt(1-d*d),.5),f'antiprism{n}')
def pyramid(n):
    r=1/(2*math.sin(math.pi/n)); return S(ring(n)+[(0,0,math.sqrt(1-r*r))],f'pyr{n}')
def cupola(n):
    # bottom 2n-gon edge k centred at angle 2pi(k+.5)/(2n); top n-gon vertex directions at edge centres of odd edges
    R=1/(2*math.sin(math.pi/2/n)); r=1/(2*math.sin(math.pi/n))
    ap=R*math.cos(math.pi/2/n)-r*math.cos(math.pi/n)
    return S(ring(2*n)+ring(n,math.sqrt(1-ap*ap),.25),f'cup{n}')
# Wythoff
def wythoff(p,name0):
    # mirrors m0,m1,m2 with angles pi/p (01), pi/3 (12), pi/2 (02)
    a=np.array([1.,0,0]); b=np.array([-math.cos(math.pi/p),math.sin(math.pi/p),0])
    c1=-math.cos(math.pi/3)/b[1]; c=np.array([0,c1,math.sqrt(1-c1*c1)])
    M=np.array([a,b,c]); refl=[np.eye(3)-2*np.outer(m,m) for m in M]
    grp=[np.eye(3)]; seen={tuple(np.round(np.eye(3),5).ravel()+0.)}
    for g in grp:
        for r in refl:
            h=r@g; k=tuple(np.round(h,5).ravel()+0.)
            if k not in seen: seen.add(k); grp.append(h)
    out={}
    for mask in itertools.product([0,.5],repeat=3):
        if not any(mask): continue
        x=np.linalg.solve(M,np.array(mask)); V=dedupe([g@x for g in grp]); out[tuple(int(2*m) for m in mask)]=S(V,f'{name0}{mask}')
    # snub: rotation subgroup orbit
    rot=[g for g in grp if np.linalg.det(g)>0]
    r01=refl[0]@refl[1]; r12=refl[1]@refl[2]; r02=refl[0]@refl[2]
    x0=np.linalg.solve(M,np.ones(3)*.5)
    f=lambda x:[np.linalg.norm(x-R@x)-1 for R in (r01,r12,r02)]
    x=fsolve(f,x0*0.9,xtol=1e-13); out['snub']=S(dedupe([g@x for g in rot]),name0+'snub')
    return len(grp),out
def sg(*c):
    o=[]
    for s in itertools.product([1,-1],repeat=3): o.append(tuple(a*b for a,b in zip(s,c)))
    return o
def pm(x,y,z): return [(a*x,b*y,z) for a in(1,-1) for b in(1,-1)]
D=lambda a,b: math.dist(a,b)-1
def solve(eq,build,guesses,name,sizes):
    for g in guesses:
        r=least_squares(eq,g,xtol=1e-15,ftol=1e-15,gtol=1e-15)
        if r.cost<1e-20:
            try: s=S(dedupe(np.array(build(r.x))),name)
            except Exception: continue
            if s.ok and s.size==sizes: return s
    raise Exception(name)
rng=np.random.default_rng(1)
def rg(n,k=3000,s=1.6): return rng.uniform(-s,s,(k,n))
def sz(**k): return tuple(sorted(sum(([int(a[1:])]*b for a,b in k.items()),[])))
def sporadic():
    L=[]
    # J84: C1 pair (+-.5,0,z1),(0,+-.5,-z1) , (+-x,0,-w),(0,+-x,w)
    L.append(solve(lambda u:[math.dist((.5,0,u[0]),(u[1],0,-u[2]))-1, D((.5,0,u[0]),(0,u[1],u[2])),D((u[1],0,-u[2]),(0,u[1],u[2]))],
      lambda u:[(.5,0,u[0]),(-.5,0,u[0]),(0,.5,-u[0]),(0,-.5,-u[0]),(u[1],0,-u[2]),(-u[1],0,-u[2]),(0,u[1],u[2]),(0,-u[1],u[2])],rg(3),'J84',sz(_3=12)))
    q=math.sqrt(.5); c45=q
    L.append(solve(lambda u:[D((.5,.5,u[0]),(u[2],0,u[1])),D((u[2],0,u[1]),(u[2]*q,u[2]*q,-u[1])),D((.5,.5,u[0]),(u[2]*q,u[2]*q,-u[1]))],
      lambda u:pm(.5,.5,u[0])+[(u[2],0,u[1]),(-u[2],0,u[1]),(0,u[2],u[1]),(0,-u[2],u[1])]+[(q,0,-u[0]),(-q,0,-u[0]),(0,q,-u[0]),(0,-q,-u[0])]+pm(u[2]*q,u[2]*q,-u[1]),rg(3),'J85',sz(_3=24,_4=2)))
    def e86(u):
        y1,z1,x2,z2,z3=u;A=(.5,0,0);B=(.5,y1,z1);C=(x2,0,z2);DD=(0,.5,z3)
        return [D(A,B),D(A,C),D(B,C),D(B,DD),D(C,DD)]
    L.append(solve(e86,lambda u:pm(.5,0,0)+pm(.5,u[0],u[1])+pm(u[2],0,u[3])+pm(0,.5,u[4]),rg(5),'J86',sz(_3=12,_4=2)))
    def e88(u):
        y1,z1,x2,z2,x4,z3,z4=u;A=(.5,0,0);B=(.5,y1,z1);C=(x2,0,z2);DD=(0,.5,z3);E=(x4,0,z4)
        return [D(A,B),D(A,C),D(B,C),D(B,DD),D(C,E),D(DD,E),D(B,E)]
    L.append(solve(e88,lambda u:pm(.5,0,0)+pm(.5,u[0],u[1])+pm(u[2],0,u[3])+pm(0,.5,u[5])+pm(u[4],0,u[6]),rg(7,20000),'J88',sz(_3=16,_4=2)))
    def e89(u):
        y1,z1,x2,z2,x4,z3,z4=u;A=(.5,.5,0);B=(.5,y1,z1);C=(x2,0,z2);DD=(0,.5,z3);E=(x4,0,z4)
        return [D(A,B),D(A,C),D(B,C),D(B,DD),D(C,E),D(DD,E),D(B,E)]
    L.append(solve(e89,lambda u:pm(.5,.5,0)+pm(.5,u[0],u[1])+pm(u[2],0,u[3])+pm(0,.5,u[5])+pm(u[4],0,u[6]),rg(7,20000),'J89',sz(_3=18,_4=3)))
    def e90(u):
        y1,z1,x2,z2,h=u;A=(.5,0,0);B=(.5,y1,z1);C=(x2,0,z2);B2=(y1,.5,h-z1);C2=(0,x2,h-z2)
        return [D(A,B),D(A,C),D(B,C),D(B,B2),D(B,C2)]
    L.append(solve(e90,lambda u:pm(.5,0,0)+pm(.5,u[0],u[1])+pm(u[2],0,u[3])+pm(0,.5,u[4])+pm(u[0],.5,u[4]-u[1])+pm(0,u[2],u[4]-u[3]),rg(5,20000,2.2),'J90',sz(_3=20,_4=4)))
    h=phi/2; x=.5+math.sqrt(.75-(h-.5)**2); y=.5+math.sqrt(.75-h*h)
    L.append(S(dedupe(pm(.5,.5,h)+pm(.5,.5,-h)+pm(x,0,.5)+pm(x,0,-.5)+pm(0,y,0)),'J91'))
    return L
def cut(P,pred,name):
    keep=[v for v in P.V if not pred(v)]; return S(keep,name)
def remove_cap(P,verts,name): return S([v for i,v in enumerate(P.V) if i not in verts],name)
def build():
    n4,t=wythoff(3,'T'); n8,o=wythoff(4,'O'); n20,i=wythoff(5,'I'); assert (n4,n8,n20)==(24,48,120)
    plat=[t[1,0,0],o[1,0,0],o[0,0,1],i[1,0,0],i[0,0,1]]
    arch=[t[1,1,0],o[1,1,0],o[0,1,1],o[0,1,0],o[1,0,1],o[1,1,1],o['snub'],i[1,1,0],i[0,1,1],i[0,1,0],i[1,0,1],i[1,1,1],i['snub']]
    fam=[prism(n) for n in range(3,11)]+[antiprism(n) for n in range(3,11)]
    ico=[p for p in plat if len(p.F)==20][0]; ID=i[0,1,0]; RID=i[1,0,1]
    pieces=[pyramid(3),pyramid(4),pyramid(5),cupola(3),cupola(4),cupola(5)]
    # rotunda: half of the icosidodecahedron across an equatorial decagon
    pent=[f for f in ID.F if len(f)==5][0]; ax=ID.V[pent].mean(0); rot=S([v for v in ID.V if v@ax>-1e-9],'rotunda'); pieces.append(rot)
    dim=[]
    # tridiminished icosahedron: remove three mutually nonadjacent vertices
    d=np.linalg.norm(ico.V[:,None]-ico.V[None],axis=2)
    for c in itertools.combinations(range(12),3):
        if all(d[a,b]>1.1 for a,b in itertools.combinations(c,2)):
            dim.append(remove_cap(ico,c,'J63')); break
    # diminished rhombicosidodecahedra: remove pentagon tops
    P5=[f for f in RID.F if len(f)==5]
    def cen(f): return RID.V[f].mean(0)
    def dj(f,g): return cen(f)@cen(g)/np.linalg.norm(cen(f))/np.linalg.norm(cen(g))<0.3
    for f,g in itertools.combinations(P5,2):
        if cen(f)@cen(g)<-.9*(cen(f)@cen(f)): dim.append(remove_cap(RID,set(f+g),'J80')); break
    for f,g,k in itertools.combinations(P5,3):
        if dj(f,g) and dj(f,k) and dj(g,k): dim.append(remove_cap(RID,set(f+g+k),'J83')); break
    sp=sporadic()
    # J92 from the 3-fold half of ID plus a hexagon
    tri=[f for f in ID.F if len(f)==3][0]; a=ID.V[tri].mean(0); a/=np.linalg.norm(a)
    hts=ID.V@a; lev=sorted(set(np.round(hts,6)),reverse=True); top=[v for v in ID.V if v@a>=lev[2]-1e-4]
    e1=[v-(v@a)*a for v in ID.V if abs(v@a-lev[2])<1e-4][0]; e1/=np.linalg.norm(e1); e2=np.cross(a,e1)
    qv=[v for v in ID.V if abs(v@a-lev[2])<1e-4]; got=None
    for off in (0,.5):
        H=[math.cos(math.pi*(k+off)/3)*e1+math.sin(math.pi*(k+off)/3)*e2 for k in range(6)]
        r=np.linalg.norm(qv[0]-(qv[0]@a)*a-H[0])
        if r<=1:
            z=lev[2]-math.sqrt(1-r*r)
            s=S(np.array(top+[p+z*a for p in H]),'J92')
            if s.ok: got=s
    assert got is not None,(len(top),lev); sp.append(got)
    base=plat+arch+fam; seeds=base+pieces+dim+sp
    for s in seeds: assert s.ok,(s.name,s.size)
    known=[]; 
    def add(s):
        for k in known:
            if iso(k,s): return False
        known.append(s); return True
    for s in base: add(s)
    nb=len(known)
    for s in pieces+dim+sp: add(s)
    pieces2=pieces+[prism(n) for n in range(3,11)]+[antiprism(n) for n in range(3,11)]
    q=list(known); 
    while q:
        P=q.pop(0)
        for Q in pieces2:
            gs={}
            for g in Q.F: gs.setdefault(len(g),[]).append(Q.F.index(g))
            if Q.name[:3] in('pri','ant'): gs={k:(v[:1] if k!=4 or Q.name!='prism3' else v[:1]) for k,v in gs.items()}
            elif Q.name.startswith('cup'): m=max(gs); gs={m:gs[m]}
            elif Q.name=='rotunda': gs={10:gs[10]}
            elif Q.name.startswith('pyr'): m=int(Q.name[3:]); gs={m:[Q.F.index(g) for g in Q.F if len(g)==m][:1]}
            for fi,f in enumerate(P.F):
                for g in gs.get(len(f),[]):
                    for r in range(len(f)):
                        W=glue(P,fi,Q,g,r)
                        if W is None: continue
                        # quick convexity test: Q must lie below all planes of P other than f
                        W,FF=W; s=S(W,P.name+'+'+Q.name,FF); assert s.ok
                        if add(s):
                            t=S(W,'check'); assert t.ok and iso(s,t)  # convex hull confirms
                            q.append(s); print(s.name,flush=True)
    return known,nb,plat,arch
if __name__=='__main__':
    known,nb,plat,arch=build()
    ext=[k for k in known[nb:]]
    big=[k for k in ext if max(k.size)>10]
    print('base',nb,'non-uniform found',len(ext),'big',len(big))
    from collections import Counter
    out=[]
    for k in known: out.append(dict(name=k.name,kind='P' if any(k is p for p in plat) else 'A' if any(k is p for p in arch) else 'fam' if k in known[:nb] else 'J',faces=k.F))
    json.dump(out,open('mysolids.json','w'))
    for k in ext: print(k.name,len(k.V),dict(Counter(k.size)))
