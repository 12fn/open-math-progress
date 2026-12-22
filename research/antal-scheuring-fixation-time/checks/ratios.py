"""Additional checks of the comparison, the construction and the limiting integral."""
from fractions import Fraction as F
from itertools import product
from math import expm1, fsum, prod

def time(r):
    N=len(r)+1
    q=[F(1)]
    for x in r: q.append(q[-1]*x)
    T=0
    for i,x in enumerate(r,1):
        up=F(i*(N-i),N)/(i+(N-i)*x)
        T+=sum(q[:i])*sum(q[i:])/(q[i]*up)
    return T/sum(q)

for N in range(3,13):
    for a,b,c,d in product(range(1,6),repeat=4):
        f=[a*(i-1)+b*(N-i) for i in range(1,N)]
        g=[c*i+d*(N-1-i) for i in range(1,N)]
        det=(N-2)*(a*d-b*c)+b*(d-b)+c*(a-c)+(b-c)**2
        assert g[0]*f[-1]-f[0]*g[-1]==(N-2)*det
        if (a>c and b<d) or (f[0]<g[0] and f[-1]>g[-1]):
            r=list(map(F,g,f))
            assert all(x>y for x,y in zip(r,r[1:]))
            assert time(r)<N*(N-1)

for m in range(1,45):
    tri={(a,i) for i in range(1,m+1) for a in range(i)}
    for k in range(1,m+1):
        available={(b,j) for b,j in tri if b<=m-k}
        for a,i in tri:
            if i<k: continue
            if a>m-k: b,j=m-i,a
            elif a+i<m and i>m-k: b,j=a,m-i
            else: b,j=a,i
            assert b<=a<=j<=i
            available.remove((b,j))
        assert not available

for N in (23,80,301):
    for e,eta in product((1,5,11),(F(1,10),F(3,4))):
        u=1-F(e,N)
        c=(eta+u)/(N-1)
        d=c+u
        r=[(c*i+d*(N-1-i))/(N-i) for i in range(1,N)]
        assert all(v==u+eta/(N-i) for i,v in enumerate(r,1))
        assert prod(r)>u**N*prod(1+eta/k for k in range(1,N))

# Numerical check only. Exact intervals use the referee's series.
def psi(x): return -expm1(-x)/x
for e,result in zip([1,3,5,11,50],[986,896,778,523,179]):
    n=50000
    vals=(e*(j+0.5)/n for j in range(n))
    avg=fsum(psi(t)*psi(e-t) for t in vals)/(n*psi(e))
    assert round(1000*avg)==result
print('Payoff grid, layer bijections, singular products and integral samples passed')
