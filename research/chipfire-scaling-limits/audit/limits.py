"""Numerical and algebraic stress tests of §§4–7. Not a PDE solver."""
from random import Random
from fractions import Fraction as F
from math import pi, sqrt, exp, log1p, cbrt, floor, ceil, isclose
rng=Random(87931)
rr=rng.randint
def G(t,z):
    return exp(-z*z/(2*t))/sqrt(2*pi*t)
def grid(r,d,k,q,A,C):
    assert (r+d)%2==0
    return (k*(d*d+r)+q*d*(d-1))//2+A*d+C
# Local walk probabilities by central recurrence and adjacent ratios.
todo={}
for l in (16,32,64,128,256,512):
    for M in (l**3-1,l**3,l**3+1):
        L=cbrt(M)
        for t in [.125,.25,.5,1,1.125,2]+[rng.uniform(.125,2) for _ in range(12)]:
            r=round(t*L*L)
            for z in [0,1/L,.5,1,2,-2,rng.uniform(-2,2)]:
                d=2*round((z*L-r%2)/2)+r%2
                if abs(d)<r: todo.setdefault(r,[]).append((l,M,L,abs(d)))
maxerr={}
central=1.0
for r in range(1,max(todo)+1):
    if r%2: central*=r/(r+1)
    for l,M,L,d in todo.get(r,[]):
        pr=central
        for i in range(r%2,d,2): pr*=(r-i)/(r+i+2)
        w=d/r
        e=-.5*r*((1+w)*log1p(w)+(1-w)*log1p(-w))
        approx=exp(e)*sqrt(2/(pi*r*(1-w*w)))
        assert abs(e+.5*d*d/r)<=r*w**4+1e-10
        if w<=.5: assert abs(pr/approx-1)<1/r
        diff=abs((M//2)*pr/L**2-G(r/L**2,d/L))
        maxerr[l]=max(maxerr.get(l,0),diff)
        assert diff<10/L**2
print('walk vs Gaussian, max absolute sampled errors',maxerr)

# Exact solution identities and averaging for signed inputs, including outside quadrant
for _ in range(3500):
    k=rng.choice([-10**40,-2,-1,0,1,10**40,rr(-500,500)])
    A,C=rr(-10**20,10**20),rr(-10**20,10**20)
    r=rr(1,10**10)
    d=2*rr(-10**20,10**20)+r%2
    for q in (0,1):
        v=grid(r,d,k,q,A,C)
        x,y=[grid(r-1,d+i,k,q,A,C) for i in (-1,1)]
        assert x+y==2*v+q and (x+y)//2==v
        assert (x+rr(0,9)+y+rr(0,9))//2>=v
        assert grid(r+2,d,k,q,A,C)-v==k
        assert sum(grid(r,d+i,k,q,A,C) for i in (-2,2))-2*v==4*(k+q)

# Round affine data for noncube masses and for exact rational grids
for _ in range(1000):
    k=rr(-20,20)
    t0,z0,p,b=[F(rr(-100,100),8) for _ in range(4)]
    t0=abs(t0)+1
    for q in (0,1):
        a=k+q
        for L in [F(rr(1,10**9)),cbrt(rr(2,10**12))]:
            r=round(t0*L*L)
            d=2*round(z0*L/2)+r%2
            A=round(L*(p-a*z0))
            C=round(L**2*(b-p*z0+a*z0*z0/2-k*t0/2))
            t,z=r/L**2,d/L
            D=b+p*(z-z0)+a*(z-z0)**2/2+k*(t-t0)/2
            err=grid(r,d,k,q,A,C)/L**2-D
            tol=0 if isinstance(L,F) else 1e-10
            assert abs(err+q*z/(2*L))<=(abs(z)/L+1/L**2)/2+tol
# General discrete boxes, including exact edges, very narrow boxes and different top parities
for trial in range(400):
    k=rr(-20,20)
    q=trial%2
    sign=2*q-1
    A,C=rr(-100,100),rr(-100,100)
    mid=F(rr(-200,200),4)
    rad=F(rr(1,80),4)
    bot=rr(0,25)
    top=bot+rr(1,18)
    prev={}
    for r in range(bot,top+1):
        curr={}
        for d in range(floor(mid-rad)-2,ceil(mid+rad)+3):
            if (r-d)%2 or abs(d-mid)>rad+1: continue
            barrier=grid(r,d,k,q,A,C)
            if r==bot or abs(d-mid)>=rad:
                value=barrier-sign*rr(0,4)
            else:
                value=(prev[d-1]+prev[d+1])//2
            assert sign*(barrier-value)>=0
            curr[d]=value
        prev=curr
print('signed floors, scaled polynomials and discrete boxes OK')
# Explicit smooth upper/lower test violations, with mixed derivatives.
# Gap = sign*(D-phi) = g*(x^2+s)+e*x*s+f*s^2, s=t0-t
for _ in range(500):
    g=F(1,10**rr(0,35))
    e,f=rr(-100,100),rr(-100,100)
    rho=h=g/(4*(abs(e)+abs(f)+1))
    x=rho*F(rr(-100,100),100)
    s=h*F(rr(0,100),100)
    for sign in (-1,1):
        k=rr(-20,20)
        a=k+int(sign==1)
        D=3+7*x+a*x*x/2-F(k,2)*s
        phi=3+7*x+(a-2*sign*g)*x*x/2-(F(k,2)+sign*g)*s-sign*(e*x*s+f*s*s)
        assert sign*(D-phi)>=g/2*(x*x+s)
        assert sign*(g*sign+sign*(e*x+2*f*s))>=g/2
# Boundary comparison with tops just ABOVE t0. Sample the top
# strips and centre, and the whole bottom in rational mesh units.
for L in (64,127,1024,65537):
    for sign in (-1,1):
        q=int(sign==1)
        k=-3
        a=k+q
        t0,z0,p,b=F(1),F(-1,3),F(3,5),F(-7,13)
        shift=F(1,16)
        A=round(L*(p-a*z0))
        C=round(L**2*(b-sign*shift-p*z0+a*z0*z0/2-k*t0/2))
        bot,top=ceil((t0-F(1,4))*L**2),L**2+1
        for r in (bot,top-2,top-1,top):
            for d in (range(-2*L,L) if r==bot else [round(L*(z0+u))+v for u in (F(-1,2),0,F(1,2)) for v in range(-2,3)]):
                if (r-d)%2: continue
                x=F(d,L)-z0
                s=t0-F(r,L**2)
                if abs(x)>F(1,2)+F(1,L) or (r!=bot and abs(x)<F(1,2) and abs(x)>F(1,L)): continue
                phi=b+p*x+a*x*x/2-k*s/2-sign*(x*x+s)
                gap=sign*(F(grid(r,d,k,q,A,C),L**2)-phi)
                if r==bot or abs(x)>=F(1,2): assert gap>0
                else: assert gap<0
print('backward gap and shifted barriers OK')

# Comparison algebra. Include exact ties in the two jets before subtracting
# epsilon z^2, negative thresholds, and rational offsets much smaller than 1 ulp.
for trial in range(1800):
    j=rr(-10**20,10**20)
    tiny=F(1,10**rr(1,60))
    aa=j+rng.choice([-tiny,0,tiny,F(1,2)])
    allowed=[k for k in range(j-2,j+3) if aa<k+1]
    required=[k for k in range(j-2,j+3) if aa>k]
    assert min(allowed)==floor(aa) and max(required)==ceil(aa)-1
    assert min(allowed)-max(required)==int(aa==j)
    R=rr(1,10**5)
    eta=rr(1,300)*tiny
    delta,eps=eta/32,eta/(16*R*R)
    assert 3*delta+eps*R**2<eta/4
    assert eta-3*delta>3*eta/4 and eta/4+eps*R**2<eta/2
    B=aa+rng.choice([0,0,tiny,1,10**10])
    a=aa-2*eps
    k=floor(a)
    assert a<k+1 and B>k
    for pt in [F(k,2)-tiny,F(k,2),F(k,2)+tiny,F(j,2)]:
        assert not (pt+delta<=F(k,2)<=pt)
    # Shift approximate jet data and strictify by a smaller quadratic.
    u=min(k+1-a,B-k)/8
    assert a+u+2*u<k+1 and B-u-2*u>k
    alpha=rr(1,10**10)
    mat=[[alpha*(1 if i==l else -1) if i%2==l%2 else 0 for l in range(4)] for i in range(4)]
    def mult(v): return [sum(t*s for t,s in zip(row,v)) for row in mat]
    v=[rr(-10**15,10**15) for _ in range(2)]
    X=[rr(-10**10,10**10) for _ in range(4)]
    grad=mult(X)
    assert grad==[alpha*(X[i]-X[(i+2)%4]) for i in range(4)]
    assert mult(grad)==[2*alpha*x for x in grad]
    assert mult(v+v)==mult(mult(v+v))==[0]*4
assert not (0>floor(0))  # a=b=0 would fail the strict lower test

# Synthetic finite samples of doubled maxima for the extremal envelopes.
# They test localization only; no assertion that envelopes solve (7).
for trial in range(20):
    t0=rng.uniform(.3,1.0)
    z0=rng.uniform(-.4,.4)
    eta=min(G(t0,z0),t0/2)
    tau,R=eta/8,10
    delta,eps=eta/32,eta/(16*R*R)
    pts=[(t,z) for t in (tau,t0,1.5,2,3) for z in (-R,z0,0,R)]
    pts.extend((rng.uniform(tau,3),rng.uniform(-R,R)) for _ in range(8))
    def f(t,z): return (G(t,z) if t<2 else 0)+eps*z*z-delta*t
    def W(t,z): return max(0,G(t,z)-t/2)
    def boundary(x): return x[0] in (tau,3) or abs(x[1])==R
    assert all(f(*x)-W(*x)<eta/2 for x in pts if boundary(x))
    assert f(t0,z0)-W(t0,z0)>3*eta/4
    alpha=1e10
    best,x,y=max((f(*x)-W(*y)-alpha*sum((u-v)**2 for u,v in zip(x,y))/2,x,y)
               for x in pts for y in pts)
    assert best>3*eta/4 and not boundary(x) and not boundary(y)
print('jump endpoints, perturbation, matrix and localization tests OK')

# Height thresholds, tail arithmetic and parity-shifted quadrature on a
# known smooth integrand G with whole-line integral 1.
lo=(2/pi)**(1/3)
t0=(2*pi)**(-1/3)
assert isclose(G(lo,0),lo/2) and isclose(G(t0,0),t0)
for t in [1e-15,lo-1e-12,lo+1e-12,2,1e10,*[10**rng.uniform(-8,8) for _ in range(800)]]:
    assert (G(t,0)>t/2)==(t<lo)
    assert t+2*G(t,0)>=3*t0-1e-12
    assert G(t,1)<=G(t,0)
for M in [1,2,3,8,10**9,*[rr(1,10**10) for _ in range(800)]]:
    L=cbrt(M); S=L*L
    n=floor(2*S)
    R=10**rng.uniform(-10,10)
    assert (M//2)*n*(n+1)/(2*R*R*S*L**5)<=(2+1/S)/R**2
    t=10**rng.uniform(-7,3)
    j=floor(t*S/2)
    assert 0<=t-2*j/S+1e-12 and t-2*j/S<=2/S+1e-12
    assert ceil(t*S)*(M//2)/L**5<=(t+1/S)/2+1e-12
for L in (8,16,32):
    val=sum(G(r/L**2,d/L)/L**3 for r in range(L**2//4,2*L**2)
             for d in range(-10*L+r%2,10*L+1,2))
    assert abs(val-7/8)<1e-9
print('height, time/space tails and parity quadrature OK')
