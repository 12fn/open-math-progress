# mpmath, tiny offsets: pair and central image, two-sided bound (3), rate of the remainder; trapezoid rule
from mpmath import *
mp.dps=50
class L:
    def __init__(s,p,k0):
        s.p=mpf(p);s.A=mpf(k0)*gamma(s.p)/sqrt(pi)
    def kKD(s,r):
        p=s.p;h=mpf(1)/8;V=log(2/r)+110/p if r<1 else 1+110/p
        k=K=D=mpf(0);n=int(V/h)+1;e=exp(h);E=mpf(1)
        for i in range(n):
            u=r*(E+1/E)/2; w=h if i else h/2
            a=(1+u)**(-p); k+=w*a; D+=w*p*u*a/(1+u)
            if u<mpf('1e-6'):
                t=mpf(1);c=mpf(1);ser=mpf(0)
                for j in range(13): ser+=c*t*2/(j+2);c*=-(p+j)/(j+1);t*=u
                G=ser
            else:
                q=1+u; a1=log(q) if p==2 else (q*q*a-1)/(2-p)
                G=2/u**2*(a1-(q*a-1)/(1-p))
            K+=w*G; E*=e
        return s.A*k,s.A*K,s.A*D
    def solve(s,y,r):   # Newton on r(1-K)=y (y signed)
        for i in range(60):
            k,K,D=s.kKD(r); d=(r*(1-K)-y)/(1+K-2*k); r-=d
            if abs(d)<r*mpf(10)**(-42): break
        return r
    def K0(s,Lw): k=s.A*(Lw+log(2)-harmonic(s.p-1)); return k,k+s.A/2   # r->0 form, error O(r log r)
    def ring(s,r):
        return s.solve(mpf(0),r)
for nm,p,k0,R0 in [('NFW',2,'5.9',2.0111),('sNFW',2.5,'4.5',1.4335),('Hern',3,'3.1',1.1335),('NFW',2,'1',.35),('NFW',2,'100',29.)]:
    l=L(p,k0);R=l.ring(mpf(R0));k,K,D=l.kKD(R);G=2*(1-k);V=4*(G-D)/G**3;A=l.A;b=A*max(l.p/2,2**l.p/l.p)
    _x=mpf(10)**-22;print('small-r form check',nstr(l.kKD(_x)[0]-l.K0(-log(_x))[0],3),nstr(l.kKD(_x)[1]-l.K0(-log(_x))[1],3));print(nm,k0,'R',nstr(R,15),'V',nstr(V,18))
    for j in (3,6,10,18,60,300,3000,10**5,10**8):
        y=mpf(10)**-j;t=log(1/y)
        # central root in L: t = Lw - log H, fixed point
        Lw=t
        for i in range(40 if j>18 else 8):
            H=l.K0(Lw)[1]-1 if j>18 else l.kKD(exp(-Lw))[1]-1; Lw=t+log(H)
        r=l.solve(-y,exp(-Lw)) if j<=18 else None
        k,K=l.K0(Lw) if j>18 else l.kKD(r)[:2];cen=1/((K-1)*(2*k-K-1))
        if j<=18:
            u=l.solve(y,R+y/G);v=l.solve(-y,R-y/G);q=lambda r:r/(lambda t:1+t[1]-2*t[0])(l.kKD(r))
            pair=(q(u)-q(v))/y; I=pair+cen; dp=nstr((pair-V)/y**2,8)
        else: I=V+cen; dp='-'
        eta=(A*log(3*A*t)+1+A/2+3*b)/(A*t)
        ok='eta>=1 n/a' if eta>=1 else str(1/(A*t*(1+eta))**2<=I-V<=1/(A*t*(1-eta))**2)
        print('  y=1e-%d I-V=%s (I-V)A^2t^2=%s remainder*t^3/log t=%s pairerr/y^2=%s bound(3):%s'%(j,nstr(I-V,10),nstr((I-V)*(A*t)**2,8),nstr(((I-V)-1/(A*t)**2)*t**3/log(t),6),dp,ok))
