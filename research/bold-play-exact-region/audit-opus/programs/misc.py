# deep-orbit checks of sections 5, 7, 10, 11 in exact/float arithmetic
from fractions import Fraction as F
import random
def B(b,r,w,x,n=4000):
    a=0*w;m=1+0*w
    for _ in range(n):
        if x>=1: return a+m
        if x<=0 or m<1e-17: return a
        y=x/b
        if y>=1: a+=m*w; m*=1-w; x=(y-1)/r
        else: m*=w; x=y
    return a
def wc(al,r):
    lo,hi=.5,1/(1+r); d=(1-r)/r**2; b=(1+al)/(1+r)
    for _ in range(60):
        w=(lo+hi)/2
        if (1-w)**2*B(b,r,w,d)>=w*(2*w-1): lo=w
        else: hi=w
    return lo
random.seed(3)
# (8) B=H o P ; (6) ; Lemma 3 ; D=0 for b<=r
m8=m6=m3=mD=-9
for _ in range(20000):
    r=random.uniform(.02,.99); p=1/(1+r); w=random.uniform(.5,p); a=r*random.random(); 
    if random.random()<.5 and r>.62: a=(r+r*r-1)*random.random()
    b=(1+a)/(1+r); x=random.random(); eps=1e-12
    P=lambda z:B(b,r,p,z); 
    if a>.02: m8=max(m8,min(abs(B(b,r,w,x)-B(p,r,w,P(x)+s)) for s in(0,1e-13,-1e-13)))
    L=max(1,b/r); m6=max(m6,x-a*L-(1+a)*P(x),(1+a)*P(x)-x)
    z=b+(1-b)*random.random()
    if r*z<b: m3=max(m3,w*B(b,r,w,r*z)-(1-w)*B(b,r,w,z+eps))
    y=1-x*random.random()
    if b<=r and x+y>=1: mD=max(mD,B(b,r,w,x)+B(b,r,w,y)-1-B(b,r,w,x+y-1+eps))
print("max|B-HoP|",m8,"(6) viol",m6,"Lemma3 max",m3,"D max",mD)
P35=B(F(4,5),F(1,2),F(2,3),F(3,5),60); print("sec10 P(3/5)<1/3:",float(P35), "2P(b)-1=",2*F(2,3)-1)
r=.75; s=r+r*r-1
print("w_c along alpha:",[(round(s*k/8,4),round(wc(s*k/8,r),6)) for k in range(1,9)])
