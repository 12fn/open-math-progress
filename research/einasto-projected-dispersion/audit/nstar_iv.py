# Independent enclosure of the slope factor: mpmath interval arithmetic, different series from the author's.
# Gamma from Stirling-free route: Gamma(x)=Gamma(x+M)/(x)_M with incomplete-gamma series at cut X, own tail.
# I_k by binomial series in b/(1+b)?  Here instead: I_k(n)=n*int_0^1 b^{3n-1}(1+b)^{-kn} db by
# composite interval Taylor-free method: substitute b=e^{-s}, use Gauss? -> use Euler-transformed 2F1:
# I_k = (1/3) 2^{-kn} 2F1(kn,1;3n+1;1/2)  (Pfaff transform of 2F1(kn,3n;3n+1;-1)).
from mpmath import mp, iv, mpf, gamma, findroot, quad, hyp2f1
mp.dps=50; iv.dps=50
def Iq(k,n): return quad(lambda u:u*u/(1+u**(1/n))**(k*n),[0,mpf(1)/8,mpf(1)/2,1])
def Ih(k,n): return mpf(2)**(-k*n)/3*hyp2f1(k*n,1,3*n+1,mpf(1)/2)
def F(n): return gamma(3*n)*gamma(1-n)/(n*gamma(n)**2)*Ih(3,n)/Ih(1,n)
for n in (mpf('.3'),mpf('.6'),mpf('.9')): print('I check',n,mp.nstr(Iq(1,n)-Ih(1,n),5),mp.nstr(Iq(3,n)-Ih(3,n),5))
r=findroot(lambda n:F(n)-1,mpf('.62')); print('root',r)
for n in ('.5','.6'): 
    n=mpf(n); print('slope S\'(0+)',n,Ih(1,n)/2*(F(n)-1),'F',F(n))
# interval version
def pos(lo,hi): return iv.mpf([lo,hi])
def G(x,X=80,N=400):   # Gamma(x), 0<x<=2 : e^{-X}X^x sum X^j/(x)_{j+1} + tail in [0,(X+1)e^{-X}]
    X=iv.mpf(X); t=1/x; s=t
    for j in range(N): t=t*X/(x+j+1); s+=t
    s+=t*pos(0,1)      # ratio <1/2 beyond N=400
    return iv.exp(-X+x*iv.log(X))*s+iv.exp(-X)*(X+1)*pos(0,1)
def H(k,n,N=220):      # 2F1(kn,1;3n+1;1/2): ratio (kn+j)/(3n+1+j)/2 < 1/2
    t=iv.mpf(1); s=t
    for j in range(N): t=t*(k*n+j)/(3*n+1+j)/2; s+=t
    return s+t*pos(0,1)
def Fi(n):
    return G(3*n)*G(1-n)/(n*G(n)**2)*H(3,n)/H(1,n)*iv.exp(-2*n*iv.log(iv.mpf(2)))
D=iv.mpf(10)**15
for m in (627237841009447,627237841009448): print('iv F-1 at',m,Fi(iv.mpf(m)/D)-1)
n=iv.mpf(3)/5
print("iv S'(0+) 3/5",iv.exp(-n*iv.log(iv.mpf(2)))/3*H(1,n)/2*(Fi(n)-1))
