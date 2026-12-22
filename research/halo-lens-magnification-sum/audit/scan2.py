from fast import *
import warnings
print('--- relative spread as a function of kappa0; minimum; 1% crossings (relative to source-average)')
for nm,n,a,b,k0c in [('NFW',3.,3.5,9.5,5.9),('sNFW',3.5,2.8,7.5,4.5),('Hern',4.,1.9,5.3,3.1)]:
    def rel(k,ref='av'):
        m,M,q,av,e=Lens(n,k).setup().spread(50); return 100*(M-m)/(av if ref=='av' else m)
    ks=np.linspace(a,b,25); r=[rel(k) for k in ks]
    from scipy.optimize import minimize_scalar
    o=minimize_scalar(rel,bounds=(a,b),method='bounded',options=dict(xatol=1e-4))
    lo=brentq(lambda k:rel(k)-1,a,o.x,xtol=1e-6); hi=brentq(lambda k:rel(k)-1,o.x,b,xtol=1e-6)
    e=brentq(lambda k:(lambda L:L.I(L.Y*(1-1e-9))-L.V)(Lens(n,k).setup()),a,b)
    print(nm,'min spread %.4f%% at k0=%.4f; quoted k0c %.1f gives %.4f%%; 1%% band [%.4f, %.4f]; I(0+)=I(Y-) at k0=%.4f'%(o.fun,o.x,k0c,rel(k0c),lo,hi,e))
print('--- wide sweep: image count, sign pattern, bounds (5),(6), constants of 3.3')
def lam_checks(L):
    lam=L.G; R=L.R; P=max(1,(L.p+1)/4); worst=[0,0,0]
    # F'',F''' exact quadratures; F'''' too
    for x in np.linspace(.5,1.5,21):
        r=R*x; v,w,u=L.grid(r); p=L.p
        l=np.log1p(u); D=L.A*p*np.dot(w,u*np.exp(-(p+1)*l)); k2=L.A*p*(p+1)*np.dot(w,u**2*np.exp(-(p+2)*l)); k3=-L.A*p*(p+1)*(p+2)*np.dot(w,u**3*np.exp(-(p+3)*l))
        k,K=L.kK(r); K1=2*(k-K);k1=-D;K2=2*k1-3*K1;K3=2*k2-4*K2
        F2=(K1-2*k1)/x/lam;F3=(K2-2*k2)/x**2/lam;F4=(K3-2*k3)/x**3/lam
        worst=[max(worst[0],abs(F2)/16),max(worst[1],abs(F3)/208/P),max(worst[2],abs(F4)/2176/P**2)]
    return worst
W=[0,0,0]; mn5=9e9; mn6=9e9; bad=0; cnt=0
for n in (2.02,2.1,2.3,2.7,3,3.5,4,5,7,12,30):
    for k0 in 10.0**np.linspace(-1.2,4,14):
        L=Lens(n,k0)
        if L.A<0.02 or L.A>1e8: continue
        try: L.setup()
        except Exception as ex: print('setup fail',n,k0,L.A,ex); continue
        cnt+=1
        rr=np.geomspace(max(L.c*1e-6,1e-280),L.R*30,400); gg=np.array([L.g(r) for r in rr]); sc=int((np.diff(np.sign(gg))!=0).sum())
        w=lam_checks(L); W=[max(a,b) for a,b in zip(W,w)]
        P=max(1,(L.p+1)/4); B=L.A/L.G; T=15+3*np.log(B*P); T6=15+3*L.p*np.log1p(np.pi*L.A)+3*np.log(P)
        ys=L.A*L.R*T*np.exp(-T); gain=L.cen(ys)*(L.A*T)**2; mn5=min(mn5,gain)
        m,M,q,av,e=L.spread(20); mn6=min(mn6,(M-m)*(L.A*T)**2)
        if sc!=1 or not(1<=B<=(1+np.pi*L.A)**L.p) or T6<T-1e-9 or M<=m: bad+=1; print('BAD',n,k0,sc,B,T,T6)
print('cases',cnt,'bad',bad,'max ratio of F2,F3,F4 to stated bounds',W,'min central*(AT)^2 (needs >=1)',mn5,'min Delta*(AT)^2 (needs>.9)',mn6)
