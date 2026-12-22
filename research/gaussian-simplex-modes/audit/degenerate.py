# exactly degenerate parameters, 60 digits: is the stated point a strict local minimum of F on sum x=B ?
from mpmath import mp,mpf,exp,log,e,findroot,sqrt
import random
mp.dps=60; random.seed(5)
def F(x,w): return sum(a*log(a/b)-a*a/2 for a,b in zip(x,w))
def probe(x,w,n=4000,special=()):
    f0=F(x,w); q=len(x); neg=0; mn=None
    for h in [mpf(10)**-k for k in (2,4,6)]:
        dirs=[list(map(mpf,v)) for v in special]
        for _ in range(n//(3*q)):
            v=[mpf(random.gauss(0,1)) for _ in range(q)]; m=sum(v)/q; dirs.append([a-m for a in v])
        for v in dirs:
            d=F([a+h*b for a,b in zip(x,v)],w)-f0
            if d<=0: neg+=1
    return neg
def curve_neg(S_i,x0,w,i,B):  # energy along the profiled curve, both sides
    pass
def low(r):   # y e^-y = r/e
    if r==1: return mpf(1)
    y=mpf(1)/2 if r>.3 else r/e
    for _ in range(400):
        f=log(y)-y-(log(r)-1); y2=y-f/(1/y-1)
        if y2<=0: y2=y/2
        if y2>=1: y2=(1+y)/2
        if abs(y2-y)<mpf(10)**-55: break
        y=y2
    return y2
def profile(w,i,u,B):  # min over others<=1 of F with x_i=u, sum=B ; returns F
    q=len(w); others=[j for j in range(q) if j!=i]; W=max(w[j] for j in others)
    lo,hi=mpf(0),mpf(1)     # multiplier c' in (0,1): x_j=low(c' w_j/W)
    for _ in range(190):
        m=(lo+hi)/2
        if sum(low(m*w[j]/W) for j in others)<B-u: lo=m
        else: hi=m
    x=[None]*q
    for j in others: x[j]=low(hi*w[j]/W)
    x[i]=u; return F(x,w)
for q in (3,4,5,7,9):
    t=mpf(q-2)/q; w=[mpf(1)]+[(1-t)*exp(2*t)/(1+t)]*(q-1); B=mpf(4*(q-1))/q
    x=[1+t]+[1-t]*(q-1); f0=F(x,w)
    d=[(profile(w,0,1+t+s*h,B)-f0)/h**4 for h in (mpf('.01'),mpf('.001')) for s in (1,-1)]
    print('flat example q',q,'neg directions',probe(x,w),'profile diff/h^4',[mp.nstr(v,6) for v in d])
    b=mpf(4)/(3*(q-2)+4)
    for nm,bb in (('R=4/3',b),('R=4/3+1e-3',(mpf(4)/3+mpf('.001'))/((q-2)+mpf(4)/3+mpf('.001'))),('R=4/3-1e-3',(mpf(4)/3-mpf('.001'))/((q-2)+mpf(4)/3-mpf('.001')))):
        w=[mpf(1)]*2+[bb*exp(1-bb)]*(q-2); B=2+(q-2)*bb; x=[mpf(1)]*2+[bb]*(q-2); f0=F(x,w)
        d=[(profile(w,0,1+h,B)-f0)/h**4 for h in (mpf('.02'),mpf('.005'),mpf('.001'))]
        print('  junction',nm,'neg random dirs',probe(x,w),'profile diff/h^4',[mp.nstr(v,6) for v in d])
# k=3 junction
w=[mpf(1)]*3+[mpf('.3')]; x=[mpf(1)]*3+[low(mpf('.3'))]
print('k=3 junction, dir (1,1,-2):',[mp.nstr(F([1+s*h,1+s*h,1-2*s*h,x[3]],w)-F(x,w),5) for s in (1,-1) for h in (mpf('.01'),)])
