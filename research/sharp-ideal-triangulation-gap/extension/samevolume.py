"""Proof that the three 16-tetrahedron volumes are exactly equal.
Impose that tetrahedra come in seven shape classes z_1..z_7. The full logarithmic gluing and
completeness equations of all three manifolds (the first with reversed orientation) become one linear
system in log z, log 1/(1-z), log (z-1)/z with integer coefficients. If all rows, constants included,
have rational rank 7 modulo the relation that the three logs sum to i pi, then a zero of seven of them (Krawczyk, ball arithmetic)
solves every equation of all three. All three then have the same shapes with the same multiplicities."""
import warnings; warnings.filterwarnings('ignore')
import snappy
from fractions import Fraction as Q
from flint import arb, acb, acb_mat, ctx
from distinguish import S
ctx.prec=200
tri=lambda z:[z,1/(1-z),(z-1)/z]
rep=[]; rows=[]; mult=[]
for k,s in enumerate(S):
    M=snappy.ManifoldHP(s)
    if k==0: M.reverse_orientation()
    sh=[complex(z) for z in M.tetrahedra_shapes('rect')]; where=[]; m=[0]*7
    for z in sh:
        hit=[(i,r) for i,w in enumerate(rep) for r in range(3) if abs(tri(w)[r]-z)<1e-9]
        if not hit: rep.append(z); hit=[(len(rep)-1,0)]
        assert len(hit)==1; where.append(hit[0]); m[hit[0][0]]+=1
    mult.append(m)
    E=[list(map(int,r)) for r in M.gluing_equations()]; n=len(sh)
    for j,r in enumerate(E):
        v=[0]*21
        for t,(i,sft) in enumerate(where):
            for a in range(3): v[3*i+(a+sft)%3]+=r[3*t+a]      # tet's a-th parameter = class parameter a+sft
        # constant in units of i pi: 2 for edges; for cusp rows fixed by the numerical value (integer)
        val=sum(c*__import__('cmath').log(tri(rep[q//3])[q%3]) for q,c in enumerate(v))/(1j*3.141592653589793)
        c=round(val.real); assert abs(val-c)<1e-7 and (j>=n or c==2), (j,val)
        assert c==(2 if j<n else 0)
        rows.append(([v[3*i]-v[3*i+2] for i in range(7) for _ in (0,)]+[v[3*i+1]-v[3*i+2] for i in range(7)]+[c-sum(v[3*i+2] for i in range(7))]))
print('classes',len(rep),'multiplicities',mult,'rows',len(rows))
def rank(R):
    red=[];use=[]
    for idx,r in enumerate(R):
        r=[Q(x) for x in r]
        for p,w in red:
            if r[p]: c=r[p]; r=[x-c*y for x,y in zip(r,w)]
        p=next((i for i,x in enumerate(r) if x),None)
        if p is None: continue
        red.append((p,[x/r[p] for x in r])); use.append(idx)
    return use
use=rank(rows); print('rank with constants',len(use),' without',len(rank([r[:-1] for r in rows])))
assert len(use)==7
def F(z):
    return acb_mat(7,1,[sum((rows[u][i]*z[i].log()-rows[u][7+i]*(1-z[i]).log() for i in range(7)),acb(0))-acb(0,arb.pi())*rows[u][14] for u in use])
def J(z): return acb_mat(7,7,[rows[u][i]/z[i]+rows[u][7+i]/(1-z[i]) for u in use for i in range(7)])
z=[acb(w.real,w.imag) for w in rep]
for _ in range(8):
    d=J(z).inv()*F(z); z=[acb((z[i]-d[i,0]).real.mid(),(z[i]-d[i,0]).imag.mid()) for i in range(7)]
rad=arb(0,'1e-40'); box=[w+acb(rad,rad) for w in z]; Y=J(z).inv(); Y=acb_mat(7,7,[acb(Y[i,j].real.mid(),Y[i,j].imag.mid()) for i in range(7) for j in range(7)])
I=acb_mat(7,7,[int(i==j) for i in range(7) for j in range(7)]); D=acb_mat(7,1,[acb(rad,rad)]*7)
Kz=-(Y*F(z))+(I-Y*J(box))*D
assert all((Kz[i,0]).abs_upper()<arb('1e-40') and box[i].imag>0 for i in range(7)); print('Krawczyk: common zero with all seven shapes positive')
