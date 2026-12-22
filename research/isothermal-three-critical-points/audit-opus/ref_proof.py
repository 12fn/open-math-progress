import sympy as sp, numpy as np
from mpmath import mp,mpf,polyroots,findroot
x,s,L,r=sp.symbols('x s L r'); mp.dps=40
Tk={1:[4,-122,165,-133,32],2:[4,-242,819,-1017,432]}
Ek={1:[16,-1560,2307,-1712,588],2:[16,-3096,11043,-13554,6075]}
Z=lambda e:sp.expand(e)==0
for k in (1,2):
    a=1-s;b=k*s;c=1-b;N=(x+2)**3*(a-b*x);V=x*(c*x-s);P=L*V-N
    A,B,C,Dd,E=k*s,-1-(2*k-1)*s,L*(1-k*s),L*((4*k-1)*s-4),L*(4-(4*k-2)*s)
    print(k,'quartic',Z((A*r**4+B*r**3+C*r**2+Dd*r+E).subs(r,x+2)-P))
    u,v,w,z=-2*b*c,(a+2*b)*c+3*b*s,-2*a*(s+2*c),2*a*s;H=u*x**3+v*x**2+w*x+z
    print(' H deriv',Z(sp.diff(N,x)*V-N*sp.diff(V,x)-(x+2)**2*H),'H form2',Z(H-(2*(x-1)*(a-b*x)*(c*x-s)-(x+2)*x*(1-s-b))),
      'H form3',Z(H-(a*c*x*(x-4)+b*x**2*(3*s-2*c*(x-1))-2*a*s*(x-1))),'H1',Z(H.subs(x,1)+3*(1-s-b)))
    print(' edge id',Z(P-((L-27)*V-(27*x*(1-x)+(a-b*x)*(1-x)**2*(x+8)))))
    T=sum(t*s**i for i,t in enumerate(Tk[k]));EE=sum(t*s**i for i,t in enumerate(Ek[k]))
    print(' discH',Z(sp.discriminant(H,x)-4*(1-s)*(1-(k+1)*s)**2*T),sp.factor(T),sp.factor(EE))
    I=12*A*E-3*B*Dd+C**2;J=72*A*C*E+9*B*C*Dd-27*A*Dd**2-27*B**2*E-2*C**3
    dP=sp.expand(sp.discriminant(sp.expand(P),x));Q=sp.cancel((4*I**3-J**2)/(27*L**2))
    print(' discP',Z(dP-L**2*Q),'deg Q in L',sp.degree(Q,L),'lead',sp.factor(sp.Poly(Q,L).LC()),'| proof lead', sp.factor(-4*k*s*(1-k*s)**3*s**2),'disc at 27',Z(dP.subs(L,27)-19683*EE))
    F=N/V; print(' Fs',sp.simplify(sp.diff(F,s)+(x+2)**3*(1+k*x)*x*(x-1)/V**2)==0)
    # Page revision: retain the product-rule terms until P=P_x=0.
    det=V*sp.diff(P,x,s)-sp.diff(V,x)*sp.diff(P,s)
    full=det+(x+2)**2*sp.diff(H,s)+sp.diff(V,s)*sp.diff(P,x)-sp.diff(V,x,s)*P
    assert Z(full)
    print(' determinant modulo P and P_x', Z(full))
    Hs=sp.lambdify((x,s),sp.diff(H,s));bd={1:lambda X:-1.8*X**3+.2*X**2+6*X+2,2:lambda X:-3.2*X**3+X**2+10*X+2}[k]
    g=max(Hs(X,S)-bd(X) for X in np.linspace(4,60,300) for S in np.linspace(0,.05,60));print(' Hs-bound max',g,'bound at 4',bd(4.))
    t=findroot(lambda q:sum(mpf(c)*q**i for i,c in enumerate(Tk[k])),mpf(['0','.034','.0175'][k]))
    h=findroot(lambda q:sum(mpf(c)*q**i for i,c in enumerate(Ek[k])),mpf(['0','.0104','.0052'][k]))
    U,Vv,W,ZZ=[sp.lambdify(s,q,'mpmath')(t) for q in(u,v,w,z)]
    m=(9*U*ZZ-Vv*W)/(2*(Vv**2-3*U*W));LL=sp.lambdify((x,s),F,'mpmath')(m,t)
    print(' tip',t,m+2,LL,mp.sqrt(LL),'edge',h, 'real roots of T:',[q for q in sp.Poly(T,s).nroots() if q.is_real])
