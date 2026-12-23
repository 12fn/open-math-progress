import sympy as sp, mpmath as mp
# A: ordinary shell, flat inside, Schwarzschild outside
M,R,E,L=sp.symbols('M R E L',positive=True);f=1-2*M/R;w=sp.sqrt(f)
v=sp.symbols('v',positive=True);g2=1/(1-v**2)
Kp=w*g2*v**2/R-g2*M/(R**2*w); Km=g2*v**2/R
sig=2*(1-w)/R; P=-( (w-1)/R - (M/(R**2*w)+2*(w-1)/R) )   # 8pi sigma, 8pi P ; K_tt hat=-M/(R^2 w)
Q=sig*g2+P*g2*v**2+(-sig+2*P)/2       # 8 pi Q(u,u)
print('Israel [K](u,u)+8piQ=0:',sp.simplify(Kp-Km+Q))
v2=sp.solve(Kp.subs(v,sp.sqrt(sp.Symbol('V'))),sp.Symbol('V'));print('outer force vanishes at v^2=',v2, 'averaged geodesic v^2 residual',sp.simplify((Kp+Km).subs(v,sp.sqrt(M/(R*w*(1+w))))))
# numerical check of the reduced potential slopes from exact metrics
sub={M:1,R:5};ff=0.6
for vv in (0.3,0.5,0.6):
    print(' v',vv,'K+',sp.N(Kp.subs(sub).subs(v,vv),5),'K-',sp.N(Km.subs(sub).subs(v,vv),5),'8piQ',sp.N(Q.subs(sub).subs(v,vv),5))
# C: weakly convex table with infinitely many bounces in finite time
mp.mp.dps=60
chi0=lambda x: mp.exp(-1/(1-4*x*x)) if abs(x)<0.5 else mp.mpf(0)
Z=mp.quad(chi0,[-.5,0,.5]); chi=lambda x: chi0(x)/Z
ell=lambda k: mp.mpf(2)**(-k); de=lambda k: mp.mpf(2)**(-k*k)
def arc(k):
    al,be=de(k)/2,de(k+1)/2; th=al+be; l=ell(k)
    s1=l*mp.sin(be)/mp.sin(th); s2=l*mp.sin(al)/mp.sin(th); r=min(s1,s2)
    I=lambda x: mp.quad(chi,[-.5,x]) if x>-.5 else mp.mpf(0)
    # displacement over the bump in frame of first tangent
    pts=[mp.mpf(i)/8-.5 for i in range(9)]
    # turning angle as fn
    X=mp.quad(lambda x: mp.cos(th*I(x)),pts,maxdegree=4)*r; Y=mp.quad(lambda x: mp.sin(th*I(x)),pts,maxdegree=4)*r
    # start straight a, bump, straight b; tangent lengths of bump tau
    tau=Y/mp.sin(th); a=s1-tau; b=s2-tau
    ex=a+X+b*mp.cos(th); ey=Y+b*mp.sin(th)
    return a,b,r,th,abs(mp.sqrt(ex**2+ey**2)/l-1),abs(mp.atan2(ey,ex)-al)/al
mp.mp.dps=25
for k in range(1,5):
    a,b,r,th,e1,e2=arc(k); print('arc',k,'straight parts >0:',a>0,b>0,'chord err',mp.nstr(e1,3),'angle rel err',mp.nstr(e2,3))
for j in range(5):
    print('C^%d size theta/r^(j+1), k=1,5,10,15,20,25:'%j,[mp.nstr((de(k)+de(k+1))/2/(ell(k)*de(k+1)/de(k))**(j+1),2) for k in (1,5,10,15,20,25)])
