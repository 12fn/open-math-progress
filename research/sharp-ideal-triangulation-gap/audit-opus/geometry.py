"""Independent rebuild of the witness and of all 32 changed knot rows.
SnapPy supplies gluing equations and approximate shapes; an own Krawczyk test in Arb
balls proves a positively oriented solution of the edge and completeness equations, and
the volume is enclosed by the dilogarithm. Regina rebuilds the face pairing."""
import warnings; warnings.filterwarnings('ignore')
import json, csv, sys, re
from pathlib import Path
import snappy, regina
from flint import acb, arb, acb_mat, ctx
ctx.prec=260
HERE=Path(__file__).resolve().parent; TOP=HERE.parent
def D(z):   # Bloch-Wigner
    w=1-z
    return z.polylog(2).imag+w.arg()*abs(z).log() 
v3=D(acb(arb('0.5'),arb(3).sqrt()/2))
def geometry(M,extra=''):
    n=M.num_tetrahedra(); assert M.is_orientable() and all(M.cusp_info('is_complete'))
    E=M.gluing_equations('log')     # rows: a_i log z + b_i log 1/(1-z) + c_i log (z-1)/z
    rows=[[int(x) for x in r] for r in E.data] if hasattr(E,'data') else [[int(E[i,j]) for j in range(3*n)] for i in range(E.shape[0])]
    k=M.num_cusps(); edges=rows[:n]; cusps=rows[n:]
    assert len(cusps)==2*k and all(sum(r[j] for r in edges)==2 for j in range(3*n))
    # n-k independent edge rows (exact rank over Q) and one row per cusp. By Neumann-Zagier the edge rows
    # have rank n-k, so the chosen ones imply the others up to the integrality check below.
    from fractions import Fraction as Q
    red=[]; use=[]
    for idx,r in enumerate(edges):
        # work modulo the tetrahedron relation a+b+c -> constant
        v=[Q(r[3*i+j]-r[3*i+2]) for i in range(n) for j in (0,1)]
        for p,w in red:
            if v[p]: c=v[p]; v=[x-c*y for x,y in zip(v,w)]
        p=next((i for i,x in enumerate(v) if x),None)
        if p is None: continue
        v=[x/v[p] for x in v]; red.append((p,v)); use.append(idx)
    assert len(use)==n-k,(len(use),n,k)
    pick=[edges[i] for i in use]+cusps[::2]; pi=arb.pi(); rhs=[acb(0,2*pi)]*(n-k)+[acb(0)]*k
    shp=[acb(arb(str(s.real())),arb(str(s.imag()))) for s in M.high_precision().tetrahedra_shapes('rect')]
    shp=[acb(arb(z.real.mid()),arb(z.imag.mid())) for z in shp]
    def F(z):
        out=[]
        for r,b in zip(pick,rhs):
            s=-b
            for i in range(n):
                L0=z[i].log(); L1=-(1-z[i]).log(); L2=acb(0,pi)-L0-L1   # log((z-1)/z), Im z>0
                s+=r[3*i]*L0+r[3*i+1]*L1+r[3*i+2]*L2
            out.append(s)
        return out
    def J(z):
        rowsJ=[]
        for r in pick:
            rowsJ.append([(r[3*i]-r[3*i+2])/z[i]+(r[3*i+1]-r[3*i+2])/(1-z[i]) for i in range(n)])
        return acb_mat(rowsJ)
    for _ in range(4):     # polish
        d=J(shp).solve(acb_mat([[x] for x in F(shp)])); shp=[z-d[i,0] for i,z in enumerate(shp)]
        shp=[acb(arb(z.real.mid()),arb(z.imag.mid())) for z in shp]
    A=J(shp).inv(); A=acb_mat([[acb(arb(A[i,j].real.mid()),arb(A[i,j].imag.mid())) for j in range(n)] for i in range(n)])
    rad=arb(0,arb(2)**-150); box=[z+acb(rad,rad) for z in shp]
    f=acb_mat([[x] for x in F(shp)]); I=acb_mat([[acb(int(i==j)) for j in range(n)] for i in range(n)])
    delta=acb_mat([[acb(rad,rad)] for _ in range(n)])
    Kr=(A*f)*acb(-1)+(I-A*J(box))*delta
    assert all(rad.contains_interior(Kr[i,0].real) and rad.contains_interior(Kr[i,0].imag) for i in range(n)),'krawczyk'
    assert all(z.imag>0 for z in box)
    # dropped edge rows are rational combinations of chosen rows and the relations a+b+c=1, so their
    # log values are constants; the enclosures below pin those constants to 2 pi i. Second cusp rows likewise vanish.
    for r,b in [(r,acb(0,2*pi)) for r in edges]+[(r,acb(0)) for r in cusps]:
        s=-b
        for i in range(n):
            L0=box[i].log(); L1=-(1-box[i]).log(); s+=r[3*i]*L0+r[3*i+1]*L1+r[3*i+2]*(acb(0,pi)-L0-L1)
        assert s.contains(0) and abs(s).upper()<arb('1e-30')
    vol=sum((D(z) for z in box),arb(0)); return vol
def main():
    ex=json.load(open(TOP/'example.json')); sig=ex['signature']
    G=json.load(open(HERE/'survivor.json'))
    T=regina.Triangulation3()
    t=[T.newTetrahedron() for _ in range(len(G)//4)]
    for f,(u,p) in enumerate(G):
        if t[f//4].adjacentTetrahedron(f%4) is None: t[f//4].join(f%4,t[u],regina.Perm4(*p))
    R=regina.Triangulation3.fromIsoSig(sig)
    print('my survivor isomorphic to signature:',T.isIsomorphicTo(R) is not None, T.isoSig(), sig)
    print('valid',R.isValid(),'ideal',R.isIdeal(),'orientable',R.isOrientable(),'connected',R.isConnected(),'vertices',R.countVertices(),'links',[(v.linkEulerChar(),v.isLinkOrientable()) for v in R.vertices()],'degrees',sorted(e.degree() for e in R.edges()),'H1',R.homology().str())
    M=snappy.Manifold(sig); v=geometry(M); print('witness',M.identify(),'\n V',v.str(40),'\n d*',(10*v3-v).str(30),'\n V/v3',(v/v3).str(20))
    print(' distinct tetrahedra at the degree 5 edge:',[len({x.tetrahedron().index() for x in e.embeddings()}) for e in R.edges() if e.degree()==5])
    old={r['knot']:r for r in csv.DictReader(open(TOP/'previous.tsv'),delimiter='\t')}
    new={r['knot']:r for r in csv.DictReader(open(TOP/'changes.tsv'),delimiter='\t')}
    import database_knotinfo; p=Path(database_knotinfo.__file__).parent/'csv_data/knotinfo_data_complete.csv'
    db={r['name']:r for r in csv.DictReader(open(p),delimiter='|')}
    dstar=10*v3-v; good=0
    for c in json.load(open(TOP/'changes.json')):
        n=c['name']; row=new[n]; pd=[list(map(int,re.findall(r'\d+',x))) for x in re.findall(r'[\[(]([\d;, ]+)[\])]',db[n]['pd_notation'])]
        pd2=c['pd']; same=sorted(map(tuple,pd))==sorted(map(tuple,pd2))
        X=snappy.Link([tuple(x) for x in pd]).exterior(); N=snappy.Manifold(c['signature'])
        iso=False
        for _ in range(20):
            try:
                iso=X.is_isometric_to(N)
                if iso: break
            except Exception: pass
            X.randomize()
        V=geometry(N); q=V/v3; m=int(q.unique_fmpz() is not None) or 0
        nn=next(i for i in range(1,60) if i*v3>V); assert (nn-1)*v3<V
        d=nn*v3-V; assert d>0 and d<dstar
        lo=nn+1; up=N.num_tetrahedra()
        ok=iso and lo==int(row['new_lower']) and up==int(row['upper']) and (row['exact']=='yes')==(lo==up); good+=ok
        print(n,'pd same' if same else 'PD DIFFERS','isometric' if iso else 'NOT SHOWN ISOMETRIC','V',V.str(20,radius=False),'n',nn,'d',d.str(14,radius=False),'c in',(lo,up),'OK' if ok else 'BAD','db volume',db[n].get('volume','')[:14])
    print('rows confirmed',good)
if __name__=='__main__': main()
