import mpmath as mp, numpy as np
mp.mp.dps=30
K,E=mp.ellipk,mp.ellipe
def e(m): return mp.re(E(m))/mp.re(K(m))
def rhs(m): x=e(m); return ((2*m-1)*x+1-m)/(3*(1-2*x)*(x-1+m))
ms=mp.re(mp.findroot(lambda m:2*E(m)-K(m),0.826)); print('m*',ms,'k*',mp.sqrt(ms))
def msol(s,b):
    c=(2*s-b)/(b+2); lo,hi=ms+mp.mpf(10)**-25,1-mp.mpf(10)**-25
    for _ in range(100):
        mid=(lo+hi)/2
        if rhs(mid)>c: lo=mid
        else: hi=mid
    return lo
def Zb(s,b): m=msol(s,b); x=e(m); return 1/(1+b/(4*s)*(1-2*x)/(x-1+m)),m
def Ninf(s,b): Z,m=Zb(s,b); c=(2*s-b)/(b+2); return 1+(1-Z)*(c*Z-1)
print('N_inf(10,8/3)',Ninf(mp.mpf(10),mp.mpf(8)/3))
# compare with cited paper (24),(26),(40)
for s,b in((10,mp.mpf(8)/3),(3,1),(6,4)):
    s=mp.mpf(s); Z,m=Zb(s,b); k2=m; KK,EE=K(m),E(m); e1=(1-k2)*KK+(2*k2-1)*EE; e2=(4*k2-1)*KK+4*(1-2*k2)*EE
    B=3*b*s*(KK-2*EE)/(4*e1+b*e2); eq=KK*b*s+b*B*(2*EE-KK)-4*B*s*(EE-(1-k2)*KK)
    Zp=1-B/s*(1-2*EE/KK); d1=4*e1+b*e2; Z2p=1-3*b*(KK-2*EE)**2/(d1**2*KK)*(8*e1+b*e2)
    print('paper eq24 residual',mp.nstr(eq,5),'Zbar ours/paper',mp.nstr(Z,12),mp.nstr(Zp,12),'N via paper Z,Z2',mp.nstr((1+s)*Zp-s*Z2p,12),mp.nstr(Ninf(s,b),12))
for b in (1,2,mp.mpf(8)/3,4,8,mp.mpf('.01'),100):
    b=mp.mpf(b); f=lambda s:(2*s-b)/(b+2)*Zb(s,b)[0]-1
    r=mp.findroot(f,(b+1.0001,3*b+6),solver='anderson',tol=1e-20); print('sigma*',mp.nstr(b,5),mp.nstr(r,12),'> b+1',r>b+1)
    g=[(2*s-b)/(b+2)*Zb(s,b)[0] for s in mp.linspace((2*b+1)/3+.01,4*b+20,60)]; assert all(x<y for x,y in zip(g,g[1:]))
for m in mp.linspace(ms,1-mp.mpf(10)**-9,2000)[:-1]:
    assert e(m)>mp.sqrt(1-m)
# section 4 numerically
for s,b in((10,8/3),(16,4),(5,1),(100,2)):
    q=s*(s+b+3)/(s-b-1)-1
    J=np.array([[-s,s,0],[1,-1,-q],[b,b,-b]],float); w,vv=np.linalg.eig(J); i=np.argmax(w.imag); xi=vv[:,i]
    g=np.linalg.solve(J.T,np.array([-2,0,-1.]))
    H=np.array([[-2,0,-2],[0,0,0],[-2,0,0.]]) # hessian of 1-X^2Z at (1,1,1)
    f2=np.zeros((3,3)); f2[0,2]=f2[2,0]=-q*g[1]; f2[0,1]=f2[1,0]=b*g[2]
    print('Hopf',s,b,'eig',w[i],'mean quad',(xi.conj()@(H-f2)@xi).real, 'scale',abs(xi.conj()@H@xi), 'left vec l.J-ish', np.linalg.norm(np.array([-(b+s-1),s-b-1,s+b+1])@vv[:,i]))
