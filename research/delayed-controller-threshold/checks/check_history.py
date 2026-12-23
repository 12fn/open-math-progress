"""Exact rational check of the non-monotone history example (Prop. 9), b=2.
History on [-1,0): v^2=30 on [-1,-1+1/100), v=0 after; v(0)=1.  v'=-w v(t-1)^2.
v is a polynomial on each [n,n+d],[n+d,n+1]; everything in Q."""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
from flint import fmpq, fmpq_poly
d=fmpq(1,100)
def integ(p): return p.integral()
def run(w,nmax=6):
    x=fmpq_poly([0,1]); 
    P=[fmpq_poly([1])-30*w*x]; m=P[0](d); P.append(fmpq_poly([m]))      # local variable on each piece starts at 0
    v=[fmpq(1),m]
    n=1
    L=[d,1-d]
    if m<0: return '+',1,v
    while n<nmax:
        # sufficient for Lemma 6 on the window [n+1,n+2] (b=2): there v>=D, v(t-1)<=v(n); e<3
        vn,vo=v[-1],v[-2]; D=vn-w*vo*vo-w*vn*vn
        if n>=2 and D>0 and w*vn*vn/D<1 and 3*w*vn<1: return '-',n,v
        new=[];cur=vn
        for p,l in zip(P,L):
            r=fmpq_poly([cur])-w*integ(p*p); new.append(r); cur=r(l)
        P=new; v.append(cur); n+=1
        if cur<0: return '+',n,v
    return '?',n,v
R=[run(w) for w in (fmpq(5,3),fmpq(14,5),fmpq(4))]
for w,r in zip(('5/3','14/5','4'),R): print('w =',w,r[0],'decided at t=',r[1],[round(float(a.p)/float(a.q),6) if a.q<10**300 else 'big' for a in r[2]])
assert [r[0] for r in R]==['+','-','+']
