"""Referee rebuild of the 13 normal surfaces from the disk counts alone: own gluing of
triangles and quads, own V-E+F, connectivity, orientability, boundary count, boundary
slope test. Regina is used only for the triangulation and for the meridian filling."""
import json,regina as R
from pathlib import Path
from database_knotinfo import link_list
rows={r['name']:r for r in link_list()[1:]}
class UF:
    def __init__(s): s.p={}
    def f(s,a):
        s.p.setdefault(a,(a,0));t=0
        while s.p[a][0]!=a: t^=s.p[a][1];a=s.p[a][0]
        return a,t
    def u(s,a,b,w=0):
        (x,i),(y,j)=s.f(a),s.f(b)
        if x==y: return (i^j)==w
        s.p[x]=(y,i^j^w);return True
for f in sorted((Path('../../upper')).glob('*.json')):
    d=json.loads(f.read_text())
    if 'mask' in d: continue
    pd=json.loads(rows[f.stem]['pd_notation']);assert pd==d['pd']
    R.RandomEngine.reseedWithDefault()
    t=R.Link.fromPD(pd).complement();t.idealToFinite();t.intelligentSimplify()
    assert t.isoSig()==d['sig'] and t.isValid() and t.isOrientable() and not t.isIdeal()
    v=d['coords'];n=t.size();assert len(v)==7*n and min(v)>=0
    pts=UF();arcs={};discs=[]
    def nq(i,a,b): return sum(v[7*i+4+j] for j in range(3) if (a^b)!=j+1)
    def quad(i):
        q=[j for j in range(1,4) if v[7*i+3+j]];assert len(q)<=1
        return (q[0],v[7*i+3+q[0]]) if q else (0,0)
    # point = (tet, a, b, k): k-th from a on edge ab; both descriptions identified
    for i in range(n):
        Q=quad(i)
        for a in range(4):
            for b in range(a+1,4):
                w=v[7*i+a]+v[7*i+b]+(Q[1] if Q[0] and (a^b)!=Q[0] else 0)
                for k in range(w): pts.u((i,a,b,k),(i,b,a,w-1-k))
    for i in range(n):
        for g in range(4):
            nb=t.tetrahedron(i).adjacentTetrahedron(g)
            if nb is None: continue
            p=t.tetrahedron(i).adjacentGluing(g);j=nb.index()
            for a in range(4):
                for b in range(4):
                    if len({a,b,g})<3: continue
                    k=0
                    while (i,a,b,k) in pts.p:
                        assert (j,p[a],p[b],k) in pts.p; pts.u((i,a,b,k),(j,p[a],p[b],k));k+=1
                    assert (j,p[a],p[b],k) not in pts.p
    use={}   # arc key -> list of (disc, direction)
    def arc(D,i,g,a,x,y,k):
        """side of disc D in face g, cutting off a, from edge ax to edge ay, k-th from a"""
        nb=t.tetrahedron(i).adjacentTetrahedron(g)
        keys=[(i,g,a,k,x,y)]
        if nb is not None:
            p=t.tetrahedron(i).adjacentGluing(g);keys.append((nb.index(),p[g],p[a],k,p[x],p[y]))
        key=min((q[:4],q[4]>q[5]) for q in keys) if nb is not None else (keys[0][:4],x>y)
        # canonical direction computed on the smaller representative
        use.setdefault(key[0],[]).append((D,key[1],nb is None,(i,a,x,k),(i,a,y,k)))
    F=0
    for i in range(n):
        for a in range(4):
            x,y,z=[b for b in range(4) if b!=a]
            for k in range(v[7*i+a]):
                D=('t',i,a,k);F+=1;discs.append(D)
                for u,w,o in ((x,y,z),(y,z,x),(z,x,y)): arc(D,i,o,a,u,w,k)
        j,c=quad(i)
        if c:
            o=[b for b in range(1,4) if b!=j]; A=(0,j);B=tuple(o)
            for q in range(c):
                D=('q',i,j,q);F+=1;discs.append(D)
                # cyclic corners: 0B0, 0B1, jB1, jB0
                def side(a,x,y,g): # cut off a
                    k=v[7*i+a]+(q if a in A else c-1-q);arc(D,i,g,a,x,y,k)
                side(0,B[0],B[1],j)           # face j: from 0B0 to 0B1
                side(B[1],0,j,B[0])           # face B0: from 0B1 to jB1
                side(j,B[1],B[0],0)           # face 0: jB1 -> jB0
                side(B[0],j,0,B[1])           # face B1: jB0 -> 0B0
    s=UF();ori=True;conn=UF();bd=UF()
    for D in discs: conn.f(D);s.f(D)
    for K,l in use.items():
        assert len(l)==(1 if l[0][2] else 2),(K,l)
        if len(l)==2:
            conn.u(l[0][0],l[1][0])
            if not s.u(l[0][0],l[1][0],1 if l[0][1]==l[1][1] else 0): ori=False
        else: bd.u(pts.f(l[0][3])[0],pts.f(l[0][4])[0])
    V=len({pts.f(p)[0] for p in list(pts.p)});E=len(use)
    comps=len({conn.f(D)[0] for D in discs});bc=len({bd.f(x)[0] for x in list(bd.p)})
    e=t.boundaryComponent(0).edge
    bw=[]
    for q in range(3):
        em=t.edge(e(q).index()).front();i=em.tetrahedron().index();a,b=em.vertices()[0],em.vertices()[1]
        k=0
        while (i,a,b,k) in pts.p:k+=1
        bw.append((e(q).index(),k))
    cuts=[int(e(q).index()!=d['mer']) for q in range(3)]
    fl=R.Triangulation3(t);assert fl.fillTorus(*cuts)
    fl.intelligentSimplify();g=fl.group();g.intelligentSimplify()
    print(f.stem,'chi',V-E+F,'components',comps,'orientable',ori,'boundary circles',bc,'boundary weights',bw,'mer',d['mer'],'filling pi1 generators',g.countGenerators(),'S3',fl.isSphere(),flush=True)
