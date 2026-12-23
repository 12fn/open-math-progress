# Independent referee check. Israel: 8piS=-([K]-h[K]); K=1/2 L_n g on tangents; n into M+.
import sympy as sp
def ricci(g,X):
    n=len(X);gi=g.inv()
    G=[[[sum(gi[a,d]*(g[d,b].diff(X[c])+g[d,c].diff(X[b])-g[b,c].diff(X[d])) for d in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    lg=sp.log(sp.sqrt(sp.Abs(1)))
    return [[sp.simplify(sum(G[a][b][c].diff(X[a])-G[a][b][a].diff(X[c]) for a in range(n))+sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for a in range(n) for d in range(n))) for c in range(b,n)] for b in range(n)]
z0=lambda R: all(x==0 for r in R for x in r)
t,R,z,p=sp.symbols('t R z phi',real=True)
U=R**2/2-z**2+4*(sp.Rational(3,2)*z*R**2-z**3)
# derive k by Weyl equations rather than trusting it
kR=sp.expand(R*(U.diff(R)**2-U.diff(z)**2)); kz=sp.expand(2*R*U.diff(R)*U.diff(z))
k=sp.expand(sp.integrate(kR,(R,0,R)))
print('k_z consistent',sp.expand(k.diff(z)-kz)==0,'harmonic',sp.simplify(U.diff(R,2)+U.diff(R)/R+U.diff(z,2))==0)
kc=-6*R**6+72*R**4*z**2+12*R**4*z+R**4/4-72*R**2*z**4-24*R**2*z**3-2*R**2*z**2
print('k matches paper',sp.expand(k-kc)==0)
g=sp.diag(-sp.exp(2*U),sp.exp(2*k-2*U),sp.exp(2*k-2*U),R**2*sp.exp(-2*U))
print('tip vacuum',z0(ricci(g,[t,R,z,p])))
# K via Lie derivative: n = w(-2R d_R + d_z), w=e^{U-k}/sqrt(1+4R^2); tangents d_t, e_s=d_R+2R d_z, d_phi.
F=lambda f:(-2*R*f.diff(R)+f.diff(z))          # drop common w>0
kt=F(U)                                         # N_n/N = Q-static ~ -K_tt hat
kphi=F(sp.log(R)-U)
# meridional curve curvature in conformal metric e^{2nu}(dR^2+dz^2), nu=k-U: K_ss*e^{nu}=K_flat + d_n nu ; upward normal, curve z=R^2
nu=k-U
# w-normalised: divide by common sqrt(1+4R^2): flat normal N=(-2R,1)/s ; flat K_ss = -t.dN/ds sign: K=<D_T N,T>
T=sp.Matrix([1,2*R])/sp.sqrt(1+4*R**2);N=sp.Matrix([-2*R,1])/sp.sqrt(1+4*R**2)
Kfl=sp.simplify((N.diff(R)/sp.sqrt(1+4*R**2)).dot(T))
ks=sp.simplify(Kfl*sp.sqrt(1+4*R**2))+F(nu)
sb=lambda e: sp.simplify(sp.expand(e.subs(z,R**2)))
kt,ks,kphi=map(sb,(kt,ks,kphi))
# hat K_tt=-kt; [K]=2K+; trace= kt+ks+kphi ; S_ab: 8pi sigma=-(2(-kt)+2tr) ; P=-(2k_i-2tr)
tr=kt+ks+kphi; sg=-2*(tr-kt); Ps=2*(tr-ks); Pp=2*(tr-kphi)
sg,Ps,Pp=map(sp.simplify,(sg,Ps,Pp))
print('tip 8pi(sigma,Ps,Pphi)',[sp.limit(e,R,0) for e in(sg,Ps,Pp)])
import mpmath as mp
fs={n:sp.lambdify(R,e,'mpmath') for n,e in dict(static=sg+Ps+Pp,ss=sg+Ps,pp=sg+Pp,d1=sg-Ps,d2=sg-Pp,sigma=sg).items()}
for n,f in fs.items():
    v=[f(mp.mpf(i)/20000) for i in range(1,1001)]; print('  ',n,'min on (0,1/20]',mp.nstr(min(v),6),'ratio static/R^2 at small' if n=='static' else '', mp.nstr(v[0]*20000**2,6) if n=='static' else '')
print('  sum static series',sp.series(sg+Ps+Pp,R,0,4))
# displaced Schwarzschild
q,th=sp.symbols('q theta',positive=True);m=sp.Rational(13,2);b=5
A=((1-m/(2*q))/(1+m/(2*q)))**2;C=(1+m/(2*q))**4
print('schw vacuum',z0(ricci(sp.diag(-A,C,C*q**2,C*q**2*sp.sin(th)**2),[t,q,th,p])))
# d_n ~ (b/q) d_q  (drop b/q/sqrt C)
kt=sp.log(A).diff(q)/2; ki=sp.log(C).diff(q)/2; tr=kt+2*ki
sg=-2*(tr-kt);P=2*(tr-ki)
for nme,e in dict(static=sg+2*P,sum=sg+P,dif=sg-P,sigma=sg).items():
    e=sp.factor(sp.cancel(sp.together(e)));print('  disk',nme,e, 'at q=5:',e.subs(q,5))
Vr=lambda x:None
r=sp.symbols('r',positive=True);L2=sp.Rational(135000,173);E2=sp.Rational(5013,4325)
V=A*(1+L2/((q**2-b**2)*C)); Vr=V.subs(q,sp.sqrt(r**2+b**2))
print('  V,V1,V2 at 12:',sp.simplify(Vr.subs(r,12)-E2),sp.simplify(Vr.diff(r).subs(r,12)),sp.N(Vr.diff(r,2).subs(r,12)))
num=sp.factor(sp.cancel(sp.together(E2-V)));n_,d_=sp.fraction(num);print('  roots of E2-V numerator q>=13:',[sp.N(x) for x in sp.Poly(n_,q).nroots() if abs(sp.im(x))<1e-9])
# Taub
q=sp.symbols('q',positive=True)
th3=sp.Rational(1,3)
g=sp.diag(-q**(-2*th3),q**(4*th3),q**(4*th3),1);x,y=sp.symbols('x y')
print('taub vacuum',z0(ricci(g,[t,x,y,q])))
kt=-sp.log(q**(-th3)).diff(q).subs(q,1);ki=-sp.log(q**(2*th3)).diff(q).subs(q,1);tr=kt+2*ki
print('  K_tt hat',-kt,'K_ii',ki,'8pi sigma',-(tr-kt),'8pi P',tr-ki)
# shell
ka=sp.symbols('kappa');kt=1;ki=-ka;tr=kt+2*ki;sg=-2*(tr-kt);P=2*(tr-ki);print('shell 8pi',sg,sp.expand(P),'SEC',sp.expand(sg+2*P),sp.expand(sg+P))
