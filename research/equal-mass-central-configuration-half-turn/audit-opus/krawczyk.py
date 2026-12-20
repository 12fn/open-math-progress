# Independent Krawczyk existence/uniqueness proof for the 14-body antipodal CC, plus symmetry checks
# on the whole enclosure.  mpmath interval arithmetic (outward rounding), 80 digits.
import sys, mpmath
from mpmath import iv, mp
mp.dps=80; iv.dps=80
def mid(x):
    return x.mid if hasattr(x,"mid") else x
ints=[int(l) for l in open('../point.txt') if l.strip()]
assert len(ints)==13
S=10**40
RHO=mpmath.mpf(sys.argv[1]) if len(sys.argv)>1 else mpmath.mpf('1e-20')
# full 14-vector of coordinates (x0x,x0y,x1x,x1y,...) ; free = all but index 1 (x0y=0)
free=[0]+list(range(2,14))
def full(z, zero):
    v=[None]*14; v[1]=zero
    for k,i in enumerate(free): v[i]=z[k]
    return v
def H(v, ctx):
    # H_a = x_a - sum_{j != (a,+)} (x_a - s x_c)/|x_a - s x_c|^3 ; j over (c,+),(c,-)
    out=[]
    for a in range(7):
        ax,ay=v[2*a],v[2*a+1]; hx,hy=ax,ay
        for c in range(7):
            for s in (1,-1):
                if c==a and s==1: continue
                dx=ax-s*v[2*c]; dy=ay-s*v[2*c+1]
                r2=dx*dx+dy*dy; r3=r2*ctx.sqrt(r2)
                hx-=dx/r3; hy-=dy/r3
        out+=[hx,hy]
    return out
def J(v, ctx):
    # dH/dv, 14x14
    M=[[ctx.mpf(0)]*14 for _ in range(14)]
    for a in range(7):
        M[2*a][2*a]+=1; M[2*a+1][2*a+1]+=1
        for c in range(7):
            for s in (1,-1):
                if c==a and s==1: continue
                dx=v[2*a]-s*v[2*c]; dy=v[2*a+1]-s*v[2*c+1]
                r2=dx*dx+dy*dy; r=ctx.sqrt(r2); r3=r2*r; r5=r3*r2
                G=[[1/r3-3*dx*dx/r5, -3*dx*dy/r5],[-3*dy*dx/r5, 1/r3-3*dy*dy/r5]]
                # term -G*d ; d depends on x_a (+I) and x_c (-s I)  (if c==a, s=-1: total 2I)
                for p in range(2):
                    for q in range(2):
                        M[2*a+p][2*a+q]-=G[p][q]
                        M[2*a+p][2*c+q]-=G[p][q]*(-s)
    return M
rows=[i for i in range(14) if i!=1]   # drop equation H_{0,y}
zt=[mpmath.mpf(n)/S for n in ints]
# point residual (interval, at exact midpoint)
zi=[iv.mpf(n)/S for n in ints]
fz=H(full(zi,iv.mpf(0)),iv); fz=[fz[i] for i in rows]
# preconditioner: inverse of float Jacobian at midpoint
Jm=J(full(zt,mpmath.mpf(0)),mp); Jm=mpmath.matrix([[Jm[i][j] for j in free] for i in rows])
C=Jm**-1
X=[iv.mpf([z-RHO,z+RHO]) for z in zt]
JX=J(full(X,iv.mpf(0)),iv); JX=[[JX[i][j] for j in free] for i in rows]
n=13
Ci=[[iv.mpf(C[i,j]) for j in range(n)] for i in range(n)]
Cf=[sum((Ci[i][k]*fz[k] for k in range(n)),iv.mpf(0)) for i in range(n)]
IminusCJ=[[ (iv.mpf(1) if i==j else iv.mpf(0)) - sum((Ci[i][k]*JX[k][j] for k in range(n)),iv.mpf(0)) for j in range(n)] for i in range(n)]
Rad=[iv.mpf([-RHO,RHO])]*n
K=[iv.mpf(zt[i]) - Cf[i] + sum((IminusCJ[i][j]*Rad[j] for j in range(n)),iv.mpf(0)) for i in range(n)]
inside=all(K[i].a> X[i].a and K[i].b < X[i].b for i in range(n))
normres=max(max(abs(f.a),abs(f.b)) for f in fz)
normCf=max(max(abs(f.a),abs(f.b)) for f in Cf)
contr=max(sum(max(abs(e.a),abs(e.b)) for e in r) for r in IminusCJ)
print("rho",mpmath.nstr(mid(RHO),3)," |f(mid)|",mpmath.nstr(mid(normres),3)," |C f|",mpmath.nstr(mid(normCf),3)," ||I-CJ(X)||",mpmath.nstr(mid(contr),3))
print("Krawczyk K(X) in int X:",inside)
Kw=max(K[i].b-K[i].a for i in range(n)); print("width of K(X)",mpmath.nstr(mid(Kw),3))
# ---- symmetry checks on the enclosure (use K(X), which contains the unique zero) ----
v=full(K,iv.mpf(0))
r2=[v[2*a]**2+v[2*a+1]**2 for a in range(7)]
print("pair radii^2:",[mpmath.nstr(mid(x.mid),12) for x in r2])
srt=sorted(range(7),key=lambda a:r2[a].mid)
gaps=[r2[srt[k+1]].a - r2[srt[k]].b for k in range(6)]
print("min radius^2 gap lower bound",mpmath.nstr(mid(min(gaps)),6)," all>0:",all(g>0 for g in gaps))
print("min radius^2 lower bound",mpmath.nstr(mid(min(x.a for x in r2)),6))
dot=v[0]*v[2]+v[1]*v[3]; cr=v[0]*v[3]-v[1]*v[2]
print("x0.x1 in",mpmath.nstr(mid(dot.a),8),mpmath.nstr(mid(dot.b),8)," x0^x1 in",mpmath.nstr(mid(cr.a),8),mpmath.nstr(mid(cr.b),8))
# all 91 pairwise distances^2 of the 14 points bounded away from 0
pts=[(v[2*a],v[2*a+1]) for a in range(7)]+[(-v[2*a],-v[2*a+1]) for a in range(7)]
md=min(((pts[i][0]-pts[j][0])**2+(pts[i][1]-pts[j][1])**2).a for i in range(14) for j in range(i))
print("min pairwise dist^2 lower bound",mpmath.nstr(mid(md),6))
# torque check: x0y=0 & x0x>0 so dropped equation H_{0,y} vanishes by torque identity
print("x0x lower bound",mpmath.nstr(mid(v[0].a),10))
# full residual of all 28 equations on K(X) (should contain 0; just display magnitude)
Hf=H(v,iv); print("max |H| over K(X) incl. dropped eq:",mpmath.nstr(max(max(abs(h.a),abs(h.b)) for h in Hf),3))
# ---- sanity: analytic Jacobian vs central finite differences (guards against a wrong J making Krawczyk vacuous) ----
p=full(zt,mpmath.mpf(0)); Ja=J(p,mp); h=mpmath.mpf('1e-30'); err=0
for j in range(14):
    pp=list(p); pm=list(p); pp[j]+=h; pm[j]-=h
    Hp=H(pp,mp); Hm=H(pm,mp)
    for i in range(14): err=max(err,abs((Hp[i]-Hm[i])/(2*h)-Ja[i][j]))
print("max |J_analytic - J_fd|",mpmath.nstr(err,3))
