"""Floating point cross-checks only. Taylor integration in x, no external packages."""
from math import sin,cos,pi,sqrt
B=2.09
D=B*.208
c=sin(pi/8)
QS=297.39119482385025
RS=.611632555212984

def series(x,y,v,f,q,threshold,n=20):
    # Expand (1-x^2)y''=2xy'+(B*y-g)/D in powers of displacement
    a=[y,v]
    b=(203+B*threshold-f*q*(1.239-.716*x*x))/D
    d=.716*f*q/D
    for k in range(n-1):
        a.append(((k*(k+1)+B/D)*a[k]+2*x*(k+1)**2*a[k+1]+b)
                 /((k+1)*(k+2)*(1-x*x)))
        b=2*x*d if k==0 else d if k==1 else 0.
    return a

def ev(a,t):
    v=d=0.
    for k in reversed(a): d,v=v+t*d,k+t*v
    return v,d

h=[1.]
for j in range(1,38):
    h.append(h[-1]*(j*(j-1)+B/D)/j**2)

def sea(r,q,end):
    b=-.716*q*.4/(B+6*D)
    a=(.4*q*1.239-203+2*D*b)/B
    H,Ht=ev(h,(1-r)/2)
    v=2*b*r+(-10-a-b*r*r)*(-Ht/2)/H
    x,y=r,0.
    for i in range(3):
        z=r+(i+1)*(end-r)/3
        y,v=ev(series(x,y,v,.94,q,-10,33),z-x)
        x=z
    return y-9,v

def solve(f,x,tol=2e-12):
    for i in range(12):
        y=f(x)
        if abs(y)<tol:return x
        h=1e-7*max(1,abs(x))
        x-=y*(2*h)/(f(x+h)-f(x-h))
    if abs(f(x))>1e-9:raise ValueError(x,f(x))
    return x

def slope(y,q,end):
    r=solve(lambda r:sea(r,q,end)[0]-y,RS)
    return sea(r,q,end)[1]

def land(x,y,v,s,n,q,end,edges=None):
    # n crossings, then continue with the final prescription up to end
    eq=None
    for i in range(n+1):
        f=.7 if s==1 else .4
        a=series(x,y,v,f,q,-1)
        if i==n:
            if x<=0<=end:eq=ev(a,-x)[0]
            return x,v,*ev(a,end-x),eq
        t=(-v-s*sqrt(v*v-4*a[2]*y))/(2*a[2])
        for j in range(9):
            u,w=ev(a,t)
            t-=u/w
            if abs(u/w)<1e-16:break
        if t<=0 or s*w>=0 or abs(ev(a,t)[0])>1e-10:raise ValueError('bad root')
        if x<=0<=x+t:eq=ev(a,-x)[0]
        x,y,v,s=x+t,0.,ev(a,t)[1],-s
        if edges is not None:edges.append(x)
    raise AssertionError

def branch(m,s,seeds=None):
    guess=2.198 if s==1 else 2.341
    def profile(z,q=QS,n=m):
        return land(0,s*z/(m*m),0,s,n,q,c)
    def match(z):
        x,v,y,w,_=profile(z)
        return w-slope(y,QS,c)
    z=solve(match,guess)
    x,v,y,w,_=profile(z)
    assert x<c and s*(-1)**m*y>0
    def at(n): # impose a zero exactly at c and match the velocity
        q=QS
        a=guess*(m/(n-.5))**2
        for j in range(12):
            a=solve(lambda b:profile(b,q,n)[0]-c,a,2e-14)
            x,v,*_=profile(a,q,n)
            q=solve(lambda r:slope(0,r,c)-v,q)
            if abs(profile(a,q,n)[0]-c)<5e-14:break
        X,V,*_=profile(a,q,n)
        assert abs(X-c)<1e-11 and abs(V-slope(0,q,c))<1e-9
        if seeds is not None:seeds[n]=(a,q)
        return q
    lo,hi=sorted([at(m),at(m+1)])
    return [z,m*m*y,m*(lo-QS),m*(hi-QS),m*(hi-lo)]

def odd(n,s):
    def profile(z):
        y=s*z*(2/n)**2
        return land(-c,y,-slope(y,QS,c),s,n,QS,c)
    def match(z):
        x,v,y,w,_=profile(z)
        return w-slope(y,QS,c)
    z=solve(match,3.319 if s==1 else 1.770)
    x,v,y,w,eq=profile(z)
    assert x<c and s*y<0
    return eq*(n/2)**2

def displaced(n):
    # double contact at Q=Q(e), both coasts on land threshold
    # Q chosen via first-to-last crossing length. Solve the two conditions
    # by holding Q fixed for the inner velocity/length solve.
    s=1
    def solve_e(q):
        def shot(e):
            l,r=sin(pi/8-e),sin(pi/8+e)
            v=-slope(0,q,l)
            x,w,*_=land(-l,0.,v,s,n-1,q,r)
            return x-r,w-slope(0,q,r)
        e=solve(lambda e:shot(e)[0],-.16032/(cos(pi/8)*n),5e-14)
        return e,shot(e)[1]
    q=solve(lambda q:solve_e(q)[1],QS)
    e,v=solve_e(q)
    return n*abs(e),q-QS

if __name__=='__main__':
    print('m sign   m^2 delta    m^2 y_coast   m(Q_lo-Q*)   m(Q_hi-Q*)   m width')
    for m in (10,11,20,21,30,40,41,80,81,160,161,320):
        for s in (1,-1):
            print('%3d %+d'% (m,s),*(f'{x:13.8f}' for x in branch(m,s)))
    print('N   (N/2)^2 y_equator, warm/icy at left')
    for n in (41,81,161,321):
        print(n,*(f'{odd(n,s):13.8f}' for s in (1,-1)))
    print('N+2   (N+2)|alpha|     Q-Q*   [two land contacts at coasts, angular shift in radians]')
    for n in (41,81,161,321):
        print(n,*(f'{x:13.8f}' for x in displaced(n)))
