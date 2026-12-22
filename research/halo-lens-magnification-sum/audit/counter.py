# Section 2.3 construction, built independently and tested numerically through f and its determinant.
from mpmath import *
mp.dps=40
h=lambda z: exp(lambertw(z)) if z!=0 else mpf(1)       # f=r log r inverse at 1
w=lambda y: exp(lambertw(-y,-1)) if y>0 else mpf(0)      # small root of -w log w = y
V=diff(lambda z:h(z)**2,0,2); print('V',V)
def sm(t): return exp(-1/t) if t>0 else mpf(0)
chi=lambda t:(lambda a:sm(1-a)/(sm(1-a)+sm(a-mpf(1)/2)) if a>mpf(1)/2 else mpf(1))(abs(t))
def S(z,D):
    B=1+V*z*z/2-(h(z)**2+h(-z)**2)/2-w(abs(z))**2/2
    return h(z)**2+chi(z/D)*B
for D in ('0.05','0.01','0.001'):
    D=mpf(D); hn=lambda z:sqrt(S(z,D))
    # C2 size of the perturbation of h on the support, and min slope; kappa=1-(f'+f/r)/2, kappa' sign
    mx=[0,0,0]; mn=9; kmin=9; kpmax=-9
    for i in range(-40,41):
        z=D*mpf(i)/40+D/977
        if abs(z)>=D: continue
        for j in range(3): mx[j]=max(mx[j],abs(diff(hn,z,j,h=D/1e6)-diff(h,z,j,h=D/1e6)))
        r=hn(z);h1=diff(hn,z,h=D/1e6);h2=diff(hn,z,2,h=D/1e6);fp=1/h1;fpp=-h2/h1**3
        mn=min(mn,h1);kmin=min(kmin,1-(fp+z/r)/2);kpmax=max(kpmax,-(fpp+(fp-z/r)/r)/2)
    print('delta',nstr(D),'C0,C1,C2 change',[nstr(t,4) for t in mx],'min h1',nstr(mn,5),'min kappa',nstr(kmin,5),'max kappa prime',nstr(kpmax,5))
    for y in (D/3,D/50,D/10**5):
        q=lambda z:hn(z)*diff(hn,z,h=y/1e6)
        W=w(y); J=-log(W)-1; H=-log(W)
        print('   y',nstr(y,4),'I-V',nstr((q(y)-q(-y))/y+1/(H*J)-V,5),'central alone',nstr(1/(H*J),5))
