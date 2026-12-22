from fast import *
def v(k): return Lens(N,k).setup().V
for N,k,y in ((3.,5.9,.45),(3.5,4.5,.35),(4.,3.1,.28)):
    L=Lens(N,k).setup();p=L.p;R=L.R
    vv,w,u=L.grid(R);l=np.log1p(u);k1=-L.D(R)/R;k2=L.A*p*(p+1)*np.dot(w,np.cosh(vv)**2*np.exp(-(p+2)*l));kap=L.kK(R)[0]
    G=L.G;L1=R*k1;Gd=-2*(kap+L1/G);Ld=L1+(k1+R*k2)*R/G;Vd=4*(Gd+Ld)/G**3-3*L.V*Gd/G
    h=1e-4;print('Vdot formula %.8f finite diff %.8f'%(Vd,k*(v(k+h)-v(k-h))/2/h),end='  ')
    Id=0
    for s,r in zip((1,-1,-1),L.imgs(y)):
        kk,K=L.kK(r);g=1+K-2*kk;f2=2*(kk-K)/r+2*L.D(r)/r;rd=r*K/g;gd=g-1+f2*rd;Id+=s*(rd-r*gd/g)/(g*y)
    print('Idot formula %.8f fd %.8f'%(Id,k*(Lens(N,k+h).setup().I(y)-Lens(N,k-h).setup().I(y))/2/h))
# huge-A brackets that failed before, and tiny overshoot at kappa0=100
print('fixed bracket'); 
for n,k in ((12,6.3),(12,39.8),(30,1.),(30,100.)):
    L=Lens(n,k); L.R=L.br(lambda r:L.kK(r)[1]-1,1e-3,np.pi*L.A*1.01)
    rr=np.geomspace(1e-250*0+1e-12,L.R*10,500);gg=np.array([L.g(r) for r in rr]);print(n,k,'A %.3g R %.4g sign changes of g'%(L.A,L.R),(np.diff(np.sign(gg))!=0).sum(),'lambda %.3g B %.3g <= (1+piA)^p %s'%(L.g(L.R),L.A/L.g(L.R),L.A/L.g(L.R)<=(1+np.pi*L.A)**L.p))
