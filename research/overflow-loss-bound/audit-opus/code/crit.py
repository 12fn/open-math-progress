from math import *
import numpy as np
from mpmath import mp, mpf, quad, inf, log1p, exp as mexp, sqrt as msqrt, pi as mpi
K=2/sqrt(pi)
L=0.99350717434
def idle(N,A):
    # mean idle via own weights sum (floats, positive terms)
    w=1.;s=1.;t=0.
    for i in range(1,N+1):
        w*=(N-i+1)/A; s+=w; t+=i*w
        if w<1e-19*s: break
    return t/s
def invE(m,upto=None):
    # returns 1/E(m,m) by direct sum of m!/(m-i)!/m^i
    w=1.;s=1.
    for i in range(1,m+1):
        w*=(m-i+1)/m; s+=w
        if w<1e-18: break
    return s
bad=[];mn=(9,);mx=(0,); mingap={}
for N in list(range(1,41))+[50,77,100,399,400,404,1000,9999,10**5,10**6,10**7]:
    A=float(N);prev=None; Gmax=3000 if N<=100 else 300 if N<=10**4 else 60 if N<=10**6 else 30
    h=1/sqrt(N); cum=0.
    for G in range(1,Gmax+1):
        d=idle(N,N+cum)
        R=N/d/invE(N*G)
        u=cum*h; y=u+2*h;q=1/(h*d);p=h*d;a=1-h*h
        # section tests
        if G>=2 and q>sqrt(2*G)+.75*h: bad.append(('7',N,G))
        if h<=.3 and q<y+p-1e-12: bad.append(('6',N,G))
        if not(y-1e-12<=q<=y+2*p+1e-12): bad.append(('4',N,G))
        if G>=25 and not(y>=6 and y*y+6*a+.5<=2*G+h*sqrt(G)): bad.append(('12',N,G))
        if not R<K: bad.append(('ub',N,G))
        if G==1 and abs(R-1)>1e-9: bad.append(('G1',N,R))
        if G>=2 and (R<=L): bad.append(('L',N,G,R))
        if G==2 and N>=2 and not R<1: bad.append(('R2',N,R))
        if G>=3 and not R>1: bad.append(('R3',N,G,R))
        if G>=3 and not R>prev: bad.append(('mono',N,G,R-prev))
        if G>=2:mn=min(mn,(R,N,G));
        mx=max(mx,(R,N,G)); prev=R; cum+=d
    print(N,Gmax,'R_last',R,'K-R times G/log:',(K-R)*Gmax/log(2*Gmax)) if N in(1,2,5,100,10**4,10**6,10**7) else 0
print('bad',bad[:20],len(bad)); print('min',mn,'max',mx)
# big G
for N,G in [(1,10**6),(3,10**6),(30,10**5)]:
    cum=0.
    for g in range(G):
        d=idle(N,N+cum); 
        if g<G-1: cum+=d
    print('big',N,G,N/d/invE(N*G),K)
mp.dps=30
c=msqrt(mpi/2)
def I(h,u):
    f=(lambda t: mexp(-u*t-(h*t-log1p(h*t))/h**2)) if h>0 else (lambda t:mexp(-u*t-t*t/2))
    return quad(f,[0,1,2,4,8,16,40,100,400])
u=1/c; print('L',1/(msqrt(mpi)*(1/I(0,u)-u)))
for h in [mpf(x)/1000 for x in (1,3,10,31,100,200,300,500,700,900,1000)]:
    J=I(h,0); assert c+2*h/3<J<=c+h and J<=c+2*h/3+c*h*h/9
    p=1/I(h,1/J)-1/J; z2=msqrt(2)*I(h/msqrt(2),0); R=1/(p*z2)
    print('h',float(h),'R2 cont',mp.nstr(R,15),'(R2-L)/h',mp.nstr((R-mpf('0.993507174343'))/h,8), 'slope of p',mp.nstr((p-(1/I(0,u)-u))/h,6))
