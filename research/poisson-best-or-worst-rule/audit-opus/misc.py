from math import comb
from flint import arb, ctx
from conv import F
ctx.prec=300
Q=10**32
a={r:v for r,v in (map(int,s.split()) for s in open('copy/switches.txt'))}
C=lambda k,l:sum((-1)**j*comb(k,j)*(a[l+j]-(2*(l+j)+1)*Q) for j in range(k+1))
print('error radius 2^16 =',2**16)
for l in (28,29,30,31,32,33,34,35,36): print('10^32*C_16(%d) ='%l,C(16,l))
# Bellman recursion over all rules, real (non-integer) means, against best cutoff
worst=0
for i in range(1,320):
    x=arb(i)/8+arb(1)/97; N=220
    p=[(-x).exp()]
    for k in range(1,N+1): p.append(p[-1]*x/k)
    S=[arb(0)]*(N+2)
    for k in range(N,0,-1): S[k]=S[k+1]+p[k]/k
    W=arb(0)
    for j in range(N,1,-1):
        A=S[j]*j
        W=W+(arb(2)/j)*(A-W if A.mid()>W.mid() else 0)
    first=p[1]+2*S[2]
    best=max(float(first),float(W)); cut=max(float(F(r,x)) for r in range(0,40))
    worst=max(worst,abs(best-cut))
print('max |Bellman - best cutoff| over 319 non-integer means in (0,40):',worst)
