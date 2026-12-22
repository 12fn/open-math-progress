"""Transition at cap 29/30: recompute with mpmath; LP-style window for the potential c; appendix over a large range;
large-cap sign test at several caps by solving the capped criticality directly."""
from mpmath import *
mp.dps=40
f=lru=None
def f(i,j): return sqrt(mpf(i+j-2)/(i*j))-sqrt(mpf(i+j-2)/(i+j))
A={i:f(1,i) for i in range(3,400)}; B={i:f(2,i) for i in range(3,400)}
C=lambda i,r:(i-r)*A[i]+r*B[i]
for d in (28,29,30,31):
    lo=max(C(i,1) for i in range(3,d+1))                 # need c>=C(i,1)
    hi=min(-C(i,r)/(r-2) for i in range(3,d+1) for r in range(3,i+1)) # need c<=-C/(r-2)
    c2=max(C(i,2) for i in range(3,d+1))
    print('cap',d,'c must lie in [',nstr(lo,10),',',nstr(hi,10),'] max c_i2',nstr(c2,6),'terminal+trivalent',nstr(C(d,1)+C(3,3),8))
print('c=0.20235 slack at 29: r=1',nstr(mpf('0.20235')-C(29,1),6),' r>=2',nstr(min(-C(i,r)-(r-2)*mpf('0.20235') for i in range(3,30) for r in range(2,i+1)),6))
print('direct link/pend all 3..29',min(B[i]+B[j]-f(i,j) for i in range(3,30) for j in range(3,30)),min(A[i]-B[i]-f(1,2) for i in range(3,30)))
# appendix
m=min((B[i]+B[j]-f(i,j),i,j) for i in range(3,300) for j in range(i,300)); print('min link gain',nstr(m[0],8),m[1:])
print('limit value i=3,j=inf',nstr(B[3]+1/sqrt(mpf(2))-1-(1/sqrt(mpf(3))-1),8),'limit both inf',nstr(2*(1/sqrt(mpf(2))-1)+1,8))
m=min((A[i]-B[i]-f(1,2),i) for i in A); print('min pend',nstr(m[0],8),m[1])
print('monotone',all(C(i+1,1)>C(i,1) for i in range(3,399)),all(C(i+1,r)<C(i,r) for i in range(3,398) for r in range(2,i+1)))
# capped labelled slopes
def LA(d):
    g=lambda t:t*sum(t**k/factorial(k) for k in range(d-1))-sum(t**k/factorial(k) for k in range(d))
    t=findroot(g,mpf('1.07') if d==4 else 1.0+mpf(1)/factorial(d-1) if d>3 else 1.4)
    x=1/sum(t**k/factorial(k) for k in range(d-1))
    R=[0]+[x*t**(i-1)/factorial(i-1) for i in range(1,d+1)]
    return x,t,sum(f(i,j)*R[i-1]*R[j] for i in range(2,d+1) for j in range(1,d+1))/t
for d in (3,4,5,6,10,29,30): x,t,u=LA(d);print('L cap',d,nstr(x,12),nstr(t,12),nstr(u,12))
# minimal n for a positive periodic gain
