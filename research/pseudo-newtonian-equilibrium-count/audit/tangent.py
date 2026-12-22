# tangential / degenerate off-axis loci: q=H/a^2 (single a-radius c), q=H/m^2, and r+s=1 (off-axis pair lands on the axis)
from core import *
import collections
def Tq(m,q):
    I,L,R=[x[0] for x in curves(m)]
    g=lambda v:2 if v>0 else 0
    return (1+g(I-q)+g(L-q)+g(R-q)) if m<Fr(1,2) else 1+2*(q<I)+2*g(L-q)
seen=collections.defaultdict(list)
for i in range(1,501,7):
    m=Fr(i,1000) if i<500 else Fr(1,2); mm=mp.mpf(m.numerator)/m.denominator; Q=H/(1-mm)**2
    if Q>1.5: continue
    sm=radii(Q*mm*mm) if m<Fr(1,2) else [c]
    k=sum(c+s>1 for s in sm); N=Tq(m,Q)+2*k; seen[N].append(float(m))
print('on q=H/a^2:',{n:(min(v),max(v),len(v)) for n,v in seen.items()})
m=Fr(1,2);print('m=1/2, q=4H: total',Tq(m,4*H)+2)
# q=H/m^2 needs a-radius: a>m so level a^2q>H, none.
# r+s=1: check axial point satisfies the horizontal equation, and that it is an interior root
for i in(38,42,45,49):
    m=Fr(i,100);mm=mp.mpf(i)/100;a=1-mm
    def f(q,j,k):
        ra,rm=radii(q*a*a),radii(q*mm*mm); return ra[j]+rm[k]-1
    for (j,k) in((0,0),(1,0),(0,1)):
        lo,hi=mp.mpf('1e-6'),min(H/a**2,mp.mpf(3)/2)*(1-mp.mpf(10)**-25)
        fl,fh=f(lo,j,k),f(hi,j,k)
        if fl*fh<0:
            for _ in range(150):
                x=(lo+hi)/2
                if f(x,j,k)*fl>0:lo=x
                else:hi=x
            q=lo;r=radii(q*a*a)[j];s=1-r;F=r-mm-a/r**2+mm/s**2+q*(a**3/r**4-mm**3/s**4)
            print('r+s=1 at mu',i/100,'pair',(j,k),'eps',mp.nstr(2*q/3,10),'axial residual',mp.nstr(F,3))
