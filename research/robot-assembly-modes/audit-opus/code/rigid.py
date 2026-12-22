from sympy import *; import random, itertools
from sympy.polys.orderings import grevlex
U,V,z,y=symbols('U V z y'); q=100003-0
def prime(n):
    p=30011
    while not(p%n==1 and isprime(p)): p+=1
    return p
def dim(eqs,p):
    G=groebner(eqs,U,V,z,y,modulus=p,order='grevlex')
    L=[Poly(g,U,V,z,y,modulus=p).monoms(order='grevlex')[0] for g in G.exprs]
    if any(sum(m)==0 for m in L): return 0
    if not all(any(m[i]==sum(m) for m in L) for i in range(4)): return 'inf'
    b=[max(m[i] for m in L if m[i]==sum(m)) for i in range(4)]
    return sum(1 for m in itertools.product(*[range(k) for k in b]) if not any(all(a<=c for a,c in zip(l,m)) for l in L))
def pose(c,rev): # moved point (c1,c2)
    return (U+y*c[1],V+z*c[0]) if rev else (U+z*c[0],V+y*c[1])
rnd=random.Random(1)
def cnt(plat,pins,r,p): return [dim([z*y-1]+[expand((pose(c,rev)[0]-a[0])*(pose(c,rev)[1]-a[1])-s) for c,a,s in zip(plat,pins,r)],p) for rev in(0,1)]
p=30011;R=lambda:rnd.randrange(1,p)
pl=[(R(),R()) for _ in range(3)];print('n=3 generic pins, [direct,reversed]',cnt(pl,[(R(),R()) for _ in pl],[R() for _ in pl],p))
for n in range(3,8):
    p=prime(n);g=next(pow(a,(p-1)//n,p) for a in range(2,p) if all(pow(a,(p-1)//n*k,p)!=1 for k in range(1,n)))
    L,Rr,r=7,19,1234; w=[(pow(g,i,p),pow(g,-i,p)) for i in range(n)]
    print('regular/regular',n,cnt([(L*a,L*b) for a,b in w],[(Rr*a,Rr*b) for a,b in w],[r]*n,p),end=' ')
    pins=[(R(),R()) for _ in w]; pl=[(L*a,L*b) for a,b in w]
    if n>=4:
        z0=R();u0,v0=R(),R(); X=[(u0+z0*a,v0+pow(z0,-1,p)*b) for a,b in pl]
        print('indep',cnt(pl,pins,[R() for _ in w],p),'compatible',cnt(pl,pins,[(x[0]-c[0])*(x[1]-c[1])%p for x,c in zip(X,pins)],p),end='')
    print(flush=True)
