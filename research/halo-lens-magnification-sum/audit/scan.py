from fast import *
N={'NFW':3.,'sNFW':3.5,'Hern':4.}
print('--- quoted densities and 1.1% cases')
for nm,ks in [('NFW',(5.9,4.55)),('sNFW',(4.5,3.55)),('Hern',(3.1,2.45))]:
    for k in ks:
        L=Lens(N[nm],k).setup(); m,M,q,av,e=L.spread(150)
        print(nm,k,'R %.8f c %.8f Y %.8f V %.10f'%(L.R,L.c,L.Y,L.V),'min==V',m==L.V,'sup %.10f at y=%.5f (y/Y %.4f)'%(M,q*L.Y,q),'100D/V %.6f 100D/max %.5f 100D/avg %.5f'%(100*(M-m)/L.V,100*(M-m)/M,100*(M-m)/av),'I(end) %.8f'%e)
print('--- figure 10 check, kappa0=1,100: I at y->0 (their grid start ~1e-2..1e-3) and at fold')
for nm in N:
    for k in (1.,100.):
        L=Lens(N[nm],k).setup(); print(nm,k,'V %.4f I(.001Y) %.4f I(.01Y) %.4f I(.2Y) %.4f I(.6Y) %.4f I(.9999Y) %.4f'%((L.V,)+tuple(L.I(q*L.Y) for q in (.001,.01,.2,.6,.9999))))
