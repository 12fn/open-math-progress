"""First Lyapunov coefficient of Theorem A, by explicit REAL centre-manifold
reduction and the planar formula of Guckenheimer-Holmes (3.4.11), in interval
arithmetic (mpmath.iv, 60 digits). No complex adjugates; different route from check.py."""
exec(open(__file__.replace('a2_lyapunov','a1_exact')).read().split('for ti in')[0])
iv.dps=60; mp.dps=60
def I(a):
    a=sp.Rational(a); return iv.mpf(int(a.p))/iv.mpf(int(a.q))
# t* enclosure from exact root isolation
(a,b),_=[i for i in H[4].intervals(eps=R(1,10**50),inf=0) if i[0][0]>0][0]
T=iv.mpf([I(a).a,I(b).b])
# reduced chart: drop x2,x6,x8
keep=[0,2,3,4,6,8]
Ks,Ps,Ss=sp.symbols('Ks Ps Ss'); y=sp.symbols('y1:7')
lift={x1:y[0],x3:y[1],x4:y[2],x5:y[3],x7:y[4],x9:y[5],x2:Ks-y[1]-y[2],x6:Ps-y[4]-y[5],x8:Ss-sum(y)}
G=[sp.expand(F[i].subs(rates).subs(u,1/t).subs(lift,simultaneous=True)) for i in keep]
base=[xs[i].subs(u,1/t) if i==0 else xs[i] for i in keep]
subs=dict(zip(y,base)); subs.update({Ks:Kt.subs(sub),Ps:Pt.subs(sub),Ss:St.subs(sub).subs(u,1/t)})
J=sp.Matrix(G).jacobian(y).subs(subs).applyfunc(sp.simplify)
assert sp.expand(J.charpoly(z).as_expr()-sum(e*z**(6-i) for i,e in enumerate(cc)))==0
Hs=[sp.Matrix(g_ for g_ in [0]) for _ in ()]
Hess=[sp.hessian(g,y) for g in G]
assert all(sp.diff(e,v)==0 for h in Hess for e in h for v in y)
def ev(e):
    p=sp.Poly(e,t); return sum((I(c_)*T**m[0] for m,c_ in p.terms()),iv.mpf(0))
A=[[ev(J[i,j]) for j in range(6)] for i in range(6)]
HH=[[[ev(h[i,j]) for j in range(6)] for i in range(6)] for h in Hess]
def B(p,q): return [sum((p[i]*h[i][j]*q[j] for i in range(6) for j in range(6) if h[i][j]!=0),iv.mpf(0)) for h in HH]
C=[ev(e) for e in cc]
def solve(M,rhs):  # Gauss with partial pivoting on intervals
    n=len(M); M=[list(r_)+[b_] for r_,b_ in zip(M,rhs)]
    for i in range(n):
        p=max(range(i,n),key=lambda q:abs(mp.mpf(M[q][i].mid)))
        M[i],M[p]=M[p],M[i]
        assert not (M[i][i].a<=0<=M[i][i].b)
        for q in range(i+1,n):
            f=M[q][i]/M[i][i]
            M[q]=[iv.mpf(0) if j<=i else M[q][j]-f*M[i][j] for j in range(n+1)]
    X=[None]*n
    for i in reversed(range(n)):
        X[i]=(M[i][n]-sum((M[i][j]*X[j] for j in range(i+1,n)),iv.mpf(0)))/M[i][i]
    return X
# omega^2: from the two parity equations of p(i w)=0. odd part: s^2 c1 - s c3 + c5=0; smaller root is the crossing
d=iv.sqrt(C[3]**2-4*C[1]*C[5]); s_=2*C[5]/(C[3]+d); s_big=(C[3]+d)/(2*C[1])
even=lambda s:-s**3+C[2]*s**2-C[4]*s+C[6]
assert even(s_).a<=0<=even(s_).b and even(s_).delta<1e-20 and not (even(s_big).a<=0<=even(s_big).b)
w=iv.sqrt(s_); print('omega^2',s_,'\nomega',w,' period',2*iv.pi/w)
# real centre basis: A a = -w b... choose A a = w b, A b = -w a with a_1=1,b_1=0  (rotation X'=-wY, Y'=wX)
I6=lambda i,j: iv.mpf(1 if i==j else 0)
def centre(A):  # kernel of (A^2+w^2) normalised a1=1,b1=0
    # unknown a2..a6,b2..b6, equations rows of A a - w b=0, A b + w a=0 ; 12 eq, 10 unknown, drop redundant pair
    rows=[];rhs=[]
    for i in range(6):
        rows.append([A[i][j] for j in range(1,6)]+[-w*I6(i,j) for j in range(1,6)]); rhs.append(-A[i][0])
        rows.append([w*I6(i,j) for j in range(1,6)]+[A[i][j] for j in range(1,6)]); rhs.append(-w*I6(i,0))
    X=solve(rows[2:],[r_ for r_ in rhs[2:]])
    return [iv.mpf(1)]+X[:5],[iv.mpf(0)]+X[5:]
a_,b_=centre(A)
At=[list(r_) for r_ in zip(*A)]
p_,q_=centre(At)   # A^T p = w q, A^T q=-w p ; the left centre plane is span(p,q)
dt=lambda p,q:sum((i*j for i,j in zip(p,q)),iv.mpf(0))
# residual check of dropped equations is implied by p(iw)=0; sanity:
for i in range(6): assert abs((dt(A[i],a_)-w*b_[i]).mid)<1e-40 and abs((dt(A[i],b_)+w*a_[i]).mid)<1e-40
g11,g12,g21,g22=dt(p_,a_),dt(p_,b_),dt(q_,a_),dt(q_,b_); D=g11*g22-g12*g21
def proj(v): r1,r2=dt(p_,v),dt(q_,v); return (g22*r1-g12*r2)/D,(g11*r2-g21*r1)/D
def comp(v): e,f=proj(v); return [c_-e*i-f*j for c_,i,j in zip(v,a_,b_)]
# H = X^2 h1 + XY h2 + Y^2 h3; DH.(−wY,wX)= XY(-2w h1+2w h3) + w h2 (X^2-Y^2) = A H + comp(B/2)
Baa,Bab,Bbb=B(a_,a_),B(a_,b_),B(b_,b_)
n1,n2,n3=[c_/2 for c_ in comp(Baa)],comp(Bab),[c_/2 for c_ in comp(Bbb)]
rows=[];rhs=[]
Z=[iv.mpf(0)]*6
for i in range(6):
    e=[w*I6(i,j) for j in range(6)]
    rows.append([-v for v in A[i]]+e+Z); rhs.append(n1[i])
    rows.append([-2*v for v in e]+[-v for v in A[i]]+[2*v for v in e]); rhs.append(n2[i])
    rows.append(Z+[-v for v in e]+[-v for v in A[i]]); rhs.append(n3[i])
S=solve(rows,rhs); h1,h2,h3=S[:6],S[6:12],S[12:]
fxx,gxx=proj(Baa); fxy,gxy=proj(Bab); fyy,gyy=proj(Bbb)
# cubic: B(X a+Y b, H) -> X^3: B(a,h1); X^2Y: B(a,h2)+B(b,h1); XY^2: B(a,h3)+B(b,h2); Y^3: B(b,h3)
add=lambda p,q:[i+j for i,j in zip(p,q)]
X3=proj(B(a_,h1)); X2Y=proj(add(B(a_,h2),B(b_,h1))); XY2=proj(add(B(a_,h3),B(b_,h2))); Y3=proj(B(b_,h3))
fxxx=6*X3[0]; fxyy=2*XY2[0]; gxxy=2*X2Y[1]; gyyy=6*Y3[1]
A3=(fxxx+fxyy+gxxy+gyyy+(fxy*(fxx+fyy)-gxy*(gxx+gyy)-fxx*gxx+fyy*gyy)/w)/16
print('GH radial cubic coefficient a (r\'=a r^3):',A3)
print('Re G21 = 8a =',8*A3)
n2=dt(a_,a_)+dt(b_,b_); print('unit-vector l1 = 8a/(2 w |v|^2) =',4*A3/(w*n2))
# transversality from H5 (exact) and implicit differentiation of p(i w, t)=0 done in real arithmetic
dz=(6*(-1)*0,) # real/imag parts of p_z(iw)
Pr=5*C[1]*s_**2-3*C[3]*s_+C[5]             # Re p'(iw)
Pi=w*(6*s_**2-4*C[2]*s_+2*C[4])            # Im p'(iw)
c1i=[I(e) for e in c1]
Qr=-c1i[0]*s_**3+c1i[2]*s_**2-c1i[4]*s_+c1i[6]; Qi=w*(c1i[1]*s_**2-c1i[3]*s_+c1i[5])
sp_=-(Qr*Pr+Qi*Pi)/(Pr**2+Pi**2); print('d Re lambda/dt =',sp_, '  d Re lambda/du =',-sp_*T*T)
print('amplitude r^2 ~ -(dRe/dt)(t-t*)/a : r^2 per (u/u*-1) =', sp_*T/A3)
others=sp.Poly(sum(sp.Float(str(mp.mpf(e.mid)),50)*z**(6-i) for i,e in enumerate(C)),z).nroots(n=20); print('spectrum',others)
