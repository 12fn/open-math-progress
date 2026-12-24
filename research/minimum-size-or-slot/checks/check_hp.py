"""The double-precision mismatches of condcheck (lines starting with MISMATCH in the files given), at 60 digits: sign of W on both sides of the switch age of the single size, from W(a)=int_a^inf Sx^2G."""
import sys,re,os
if not __debug__: sys.exit("refuses to run under python -O")
from mpmath import mp,mpf,exp,log,findroot
mp.dps=60
def I(n,d,c,k,a,b): # int_a^b e^{-ct}(1-d e^{-kt})^n dt, b None = infinity
    C=[1,n,n*(n-1)//2,n*(n-1)*(n-2)//6]; return sum((-1)**j*C[j]*d**j*(exp(-(c+j*k)*a)-(0 if b is None else exp(-(c+j*k)*b)))/(c+j*k) for j in range(n+1))
n=0; here=os.path.dirname(os.path.abspath(__file__))
files=sys.argv[1:] or [os.path.join(here,'condcheck_mismatch.txt')]
for L in (l for f in files for l in open(f) if l.startswith('MISMATCH')):
    g=lambda s:mpf(re.search(r'\b%s=([-\d.e+]+)'%s,L).group(1)); k,phi,m,xb,B=map(g,('k','phi','m','xb','B')); d=1-xb; am=log(d/(1-m))/k
    R=lambda c:I(3,d,1,k,am,c)+exp(phi*c)*I(3,d,1+phi,k,c,None)-B
    l,u=am,mpf(60); assert R(l)<0<R(u)
    for _ in range(220):
        z=(l+u)/2
        if R(z)<0: l=z
        else: u=z
    c=(l+u)/2; E3=exp(phi*c)*I(3,d,1+phi,k,c,None); E2=exp(phi*c)*I(2,d,1+phi,k,c,None); q=phi*E3/(I(2,d,1,k,0,c)+E2); xs=(3*k-q)/(1+3*k); p=(1+3*k)*(1-xs*E2/E3)
    def W(a):
        t=lambda lo,hi,al:al*(1+0)*I(3,d,1,k,lo,hi)-(1+3*k)*xs*I(2,d,1,k,lo,hi)
        if a>=c: return exp(phi*c)*((1+3*k-p)*I(3,d,1+phi,k,a,None)-(1+3*k)*xs*I(2,d,1+phi,k,a,None))
        s=exp(phi*c)*((1+3*k-p)*I(3,d,1+phi,k,c,None)-(1+3*k)*xs*I(2,d,1+phi,k,c,None))
        return s+t(max(a,am),c,1+3*k-p)+(t(a,am,1+3*k) if a<am else 0)
    assert p>0 and all(W(c*i/400)<0 for i in range(400)) and all(W(c+mpf(i)/50)>0 for i in range(1,400)),L
    n+=1
assert n>0,"no mismatch lines found"
print(n,"mismatches re-examined at 60 digits: in each the single size satisfies the optimality conditions, as Theorem 2 says")
