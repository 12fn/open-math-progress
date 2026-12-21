# spot-check of proof §9 eq (15): k=h+1, N = 1 mod 2D, s/2 - log D - loglog D -> z, Q -> 1 + 4/pi^2 e^{-z}
import numpy as np, math
from math import comb
from scipy.optimize import minimize_scalar
def run(D,zz):
    k=D//2+1; h=D//2; th=math.pi/D
    s=np.array([(-1)**(comb(t,k)%2) for t in range(D)],float)
    jj=np.arange(D); zeta=np.exp(2j*np.pi/D)
    c=np.array([np.mean(s*zeta**(-j*np.arange(D))) for j in jj])
    target=2*D*D*(math.log(D)+math.log(math.log(D))+zz)/math.pi**2
    N=int(math.ceil(target)); N+= (1-N)%(2*D)
    def ov(a):  # real symmetric bra (cos a, sin a)
        return -abs(np.sum(c*((math.cos(a)+math.sin(a)*zeta**jj)/math.sqrt(2))**N))
    # search both real centers a=pi/4 (u_0) and a=-pi/4 (u_h)
    best=0
    for a0 in (math.pi/4,-math.pi/4):
        r=minimize_scalar(ov,bounds=(a0-0.05,a0+0.05),method='bounded',options={'xatol':1e-13})
        best=max(best,-r.fun)
    C=0.5; p=0.5; R=p
    f=1
    while f<=h:
        if not k&f: R*=math.cos(f*th)
        f*=2
    x=(N-k+1)*th; pred=2*R*abs(math.cos(x))*math.cos(th)**N
    sN=N*th*th
    H=2/(D*math.cos(th)); fin=1+N*H*math.cos(th)**N
    print("   finite-D 1+N*H*tau = %.5f" % fin)
    print('D=%d k=%d N=%d z_target=%.2f z_actual=%.3f  Q=(M-C)/pred=%.5f   limit 1+4/pi^2 e^-z=%.5f'%(D,k,N,zz,sN/2-math.log(D)-math.log(math.log(D)),(best-C)/pred,1+4/math.pi**2*math.exp(-(sN/2-math.log(D)-math.log(math.log(D))))))
for D in (16,32,64,128,256):
    for zz in (0,2):
        run(D,zz)
