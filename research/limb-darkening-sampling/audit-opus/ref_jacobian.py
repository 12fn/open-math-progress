from mpmath import *
import random
mp.dps=50
s=sqrt(18);J=lambda v:9*s*(atan(s*(v-mpf(2)/3))+s*(v-mpf(2)/3)/(1+18*(v-mpf(2)/3)**2)); D=12+J(1)-J(0)
def F(u,w,h):
    S=D*u;r=cbrt(w);p=r*sqrt(h)
    if S<=12: return r+8*(S/12)*p-(4*S/12-1)*p, -8*(S/12)*p,(4*S/12-1)*p
    a,b=mpf(0),mpf(1)
    for _ in range(165):
        m=(a+b)/2
        if J(m)-J(0)<D*(1-u):a=m
        else:b=m
    v=(a+b)/2;X=p/(2*((v-mpf(2)/3)**2+mpf(1)/18));y=8*v*X/3
    return r+y-X,-y,X
random.seed(5); worst=0
sp=12/D
pts=[[mpf(random.uniform(.01,.99)) for _ in range(3)] for _ in range(60)]+[[sp+d,mpf('.4'),mpf('.7')] for d in (mpf('1e-6'),-mpf('1e-6'),mpf('1e-9'),-mpf('1e-9'))]
e=mpf('1e-14')
for x in pts:
    M=matrix(3,3)
    for j in range(3):
        a=list(x);b=list(x);a[j]+=e;b[j]-=e
        A,B=F(*a),F(*b)
        for i in range(3):M[i,j]=(A[i]-B[i])/(2*e)
    worst=max(worst,abs(abs(det(M))/(D/9)-1))
print('worst relative Jacobian error',nstr(worst,5)); print('seam jump',[nstr(a-b,5) for a,b in zip(F(sp+mpf('1e-20'),.4,.7),F(sp-mpf('1e-20'),.4,.7))])
