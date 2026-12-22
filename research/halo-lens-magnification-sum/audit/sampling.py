# Does a source grid that stops at y_min/Y explain the quoted k0c and lower band ends?
from fast import *
for nm,n,k0c,lo,hi,a,b in [('NFW',3.,5.9,4.5,7.8,3.5,9.5),('sNFW',3.5,4.5,3.5,6.,2.8,7.5),('Hern',4.,3.1,2.4,4.3,1.9,5.3)]:
    for q0 in (1e-3,3e-3,1e-2,2e-2,3e-2):
        fr=np.concatenate([np.geomspace(q0,.05,6),np.linspace(.06,.9995,60)])
        def rel(k):
            L=Lens(n,k).setup(); I=np.array([L.I(q*L.Y) for q in fr]); return 100*np.ptp(I)/I.mean()
        def e(k):
            L=Lens(n,k).setup(); return L.I(q0*L.Y)-L.I(.9995*L.Y)
        kc=brentq(e,a,b,xtol=1e-5)
        print(nm,'y_min/Y=%g'%q0,'ends equal at %.3f (quoted %.1f)'%(kc,k0c),'1%% band [%.3f,%.3f] (quoted %.1f-%.1f)'%(brentq(lambda k:rel(k)-1,a,kc,xtol=1e-4),brentq(lambda k:rel(k)-1,kc,b,xtol=1e-4),lo,hi),'spread at quoted k0c %.3f%%'%rel(k0c))
