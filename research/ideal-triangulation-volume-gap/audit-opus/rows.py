"""Independent check of rows: exterior from the KnotInfo PD (own reader), SnapPy
isometry with the published signature, own interval Krawczyk volume bound."""
import csv,json,random,sys,re,warnings; warnings.filterwarnings('ignore')
from pathlib import Path
import database_knotinfo,snappy,regina
from flint import arb,acb,arb_mat,acb_mat,ctx,fmpq
ctx.prec=212
csv.field_size_limit(10**9)
src={}
for r in csv.DictReader(open(Path(database_knotinfo.__file__).parent/'csv_data/knotinfo_data_complete.csv',encoding='utf8'),delimiter='|'):
    m=re.fullmatch(r'\[\[10, (\d+)\], hyperbolic, not in census\]',r['tetrahedral_census_name'].strip())
    if m: src[r['name']]=(int(m[1]),json.loads(r['pd_notation']),r['volume'])
T=list(csv.DictReader(open('../knots.tsv'),delimiter='\t'))
assert len(src)==2772 and [r['knot'] for r in T]==list(src)
def Li2im(z): return z.polylog(2).imag
def D(z): return Li2im(z)+(1-z).arg()*abs(z).log()
v3=D(acb(0,arb.pi()/3).exp())
def cvol(M):
    """interval Newton (Krawczyk) on the rectangular gluing equations of SnapPy's
    combinatorial data, verified; volume = sum of Bloch-Wigner"""
    n=M.num_tetrahedra(); eq=M.gluing_equations('rect'); shp=M.high_precision().tetrahedra_shapes('rect')
    z0=[acb(arb(str(s.real())),arb(str(s.imag()))) for s in shp]
    z0=[acb(z.real.mid(),z.imag.mid()) for z in z0]
    # choose n independent equations numerically : use log form derivative a/z - b/(1-z)
    def f(z,e):
        a,b,c=e; w=acb(c)
        for x,p,q in zip(z,a,b): w*=x**p*(1-x)**q
        return w-1
    def row(z,e):
        a,b,c=e; w=acb(c)
        for x,p,q in zip(z,a,b): w*=x**p*(1-x)**q
        return [w*(p/x-q/(1-x)) for x,p,q in zip(z,a,b)]
    # pick rows by float elimination
    A=[[complex(float(u.real.mid()),float(u.imag.mid())) for u in row(z0,e)] for e in eq]
    sel=[];Q=[]; nm=lambda v:sum(abs(x)**2 for x in v)**.5
    for i in list(range(len(eq)))[::-1]:
        v=A[i][:]; w0=nm(v)
        for _ in range(2):
            for q in Q:
                c=sum(x.conjugate()*y for x,y in zip(q,v)); v=[y-c*x for x,y in zip(q,v)]
        w=nm(v)
        if w>1e-6*max(1,w0): Q.append([x/w for x in v]); sel.append(i)
        if len(sel)==n: break
    assert len(sel)==n
    E=[eq[i] for i in sel]
    rad=arb(2)**-90
    X=[acb(z.real+arb(0,rad),z.imag+arb(0,rad)) for z in z0]
    J0=acb_mat([row(z0,e) for e in E]).inv(); Y=acb_mat([[acb(J0[i,j].real.mid(),J0[i,j].imag.mid()) for j in range(n)] for i in range(n)])
    F=Y*acb_mat([[f(z0,e)] for e in E]); JX=Y*acb_mat([row(X,e) for e in E])
    for i in range(n):
        s=F[i,0]
        err=abs(s)+sum((abs((1 if i==j else 0)-JX[i,j]) for j in range(n)),arb(0))*rad*arb(2).sqrt()
        assert err<rad
    assert all(x.imag>0 for x in X)
    # remaining gluing equations: value near 1; and arg sums = 2 pi (edges)
    for e in eq: assert f(X,e).contains(0) and abs(f(X,e))<arb('1e-7')
    return sum((D(x) for x in X),arb(0))
random.seed(20261222)
gap=[r['knot'] for r in T if r['exact']=='yes' and r['lower_method']!='volume']; imp=[r['knot'] for r in T if r['saved']!='0']
assert len(gap)==100 and len(imp)==14
pick=sorted(set(gap)|set(imp)|set(random.sample([r['knot'] for r in T],60))|{'10_83','10_86'})
R={r['knot']:r for r in T}
def iso_full(A,B):
    for _ in range(40):
        try:
            if A.is_isometric_to(B): 
                I=A.is_isometric_to(B,return_isometries=True); return True,any(i.extends_to_link() for i in I)
        except RuntimeError: pass
        A.randomize();B.randomize()
    return False,None
bad=0;ext=0
for k in pick:
    r=R[k]; N,pd,vs=src[k]
    sig=r['isosig']; rt=regina.Triangulation3.fromIsoSig(sig)
    assert rt.size()==int(r['upper']) and rt.isOrientable() and rt.isIdeal() and rt.countVertices()==1 and rt.isValid() and rt.isConnected() and rt.homology().isZ()
    M=snappy.Manifold(sig); assert M.num_cusps()==1 and M.num_tetrahedra()==int(r['upper'])
    L=snappy.Link([tuple(x) for x in pd]); assert len(L.link_components)==1
    X=L.exterior(); ok,_=iso_full(X.copy(),M.copy())
    if not ok: bad+=1; print('NOT ISOMETRIC',k)
    # M's own shape data: solve with positive tetrahedra
    M.set_peripheral_curves('shortest'); assert M.solution_type()=='all tetrahedra positively oriented',(k,M.solution_type())
    V=cvol(M); s=10**12
    lo,hi=[int(r[x].replace('.','')) for x in ('V_lo','V_hi')]
    assert hi==lo+1 and lo<V*s and V*s<hi,(k,V)
    n=int((V/v3).ceil().unique_fmpz()); g=n*v3-V; low=n+(1 if g<arb(fmpq(78,1000)) else 0)
    gl,gh=[int(r[x].replace('.','')) for x in ('gap_lo','gap_hi')]
    assert gl<g*s<gh and n==int(r['Thurston']) and low==int(r['lower']) and N==int(r['KnotInfo_upper']) and int(r['saved'])==N-M.num_tetrahedra() and (r['exact']=='yes')==(low==M.num_tetrahedra())
print('rows checked',len(pick),'not isometric',bad)
from collections import Counter
print(Counter((r['lower_method'],r['exact']) for r in T),Counter(int(r['upper'])-int(r['lower']) for r in T))
# whole-table floating pass: signature sizes and KnotInfo's own volume column
w=max(abs(float(src[r['knot']][2])-float(r['V_lo'])) for r in T); print('max |V - KnotInfo volume|',w,[r['knot'] for r in T if abs(float(src[r['knot']][2])-float(r['V_lo']))>1e-7][:10])
print('minimum KnotInfo bracket upper minus lower',min(int(r['KnotInfo_upper'])-int(r['upper']) for r in T))
print({k:str(snappy.Manifold('10_83').volume()) for k in [1]},R['10_83']['V_lo'],R['10_86']['V_lo'],snappy.Manifold('10_86').volume())
