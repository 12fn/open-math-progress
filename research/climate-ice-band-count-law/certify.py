"""Exact checks at Q*. Run with python3 -B certify.py from here."""
import sys
from functools import lru_cache
sys.path.insert(0, '../climate-equilibria-one-insolation')
from bounds import (S,I,box,require,B,D,coast as c,ice,sea,land,sun,P,ph,
                    poly,Fraction,modes,K)
from check_limit import ocean,check

def interval(a,b):
    return I(box(a).lo,box(b).hi)

def center(x):
    n=(x.lo+x.hi)//2
    return I(n,n)

def inside(x,a,b):
    return x.lo>box(a).hi and x.hi<box(b).lo

def show(*args):
    print(*[(x.lo/S,x.hi/S) if isinstance(x,I) else x for x in args])

check(['.611632','.611633'])
def q_at(r):
    g=ocean(r,297)[0]
    return 297+g/(g-ocean(r,298)[0])
rlo,rhi=map(box,['.61163255521298399103326435','.61163255521298399103326436'])
require(ocean(rlo,q_at(rlo))[1].hi<0<ocean(rhi,q_at(rhi))[1].lo,'refine')
rstar=interval(rlo,rhi)
Q=q_at(rstar)
require(inside(Q,'297.3911948238','297.3911948239'),'forcing')
_,_,gr,jr=ocean(rstar,Q)
g1,j1,*_=ocean(rstar,298)
g0,j0,*_=ocean(rstar,297)
A=D*(1-c*c)
slope=A*(j1-j0-jr*(g1-g0)/gr)
robin=A*jr/gr
show('Q, flux derivatives Q, y',Q,slope,robin)

# Regular and logarithmic polar modes. U may have signed coefficients.
N=100
u=[box(0)]
for j in range(1,N):
    u.append(((j*(j-1)+B/D)*u[-1]+(2*j-1)*ph[j-1]-2*j*ph[j])/(j*j))
require(all(0<a.lo and a.hi<=100*S for a in ph[:N]),'short H')
require(max(abs(u[-1].lo),abs(u[-1].hi))<1000*S,'short U')
z=Fraction(31,100)
require(S*1000*z**(N-1)*(N/(1-z)+z/(1-z)**2)<1,'short tail')
def log_unit(x): # 1 <= x <= 2
    require(inside(x,'.9999','2.0001'),'log')
    y=(x-1)/(x+1)
    v=box(0)
    for i in range(39,-1,-1):
        v=1/box(2*i+1)+y*y*v
    return 2*y*v+I(-1,1)

log2=log_unit(box(2))
def logpoint(x):
    j=0
    while x.lo<S:
        x=2*x
        j+=1
    return log_unit(x)-j*log2

@lru_cache(None)
def point(n):
    x=I(n,n)
    t=(1-x)/2
    require(0<t.lo and t.hi<=31*S//100,'polar range')
    h,dh=poly(ph[:N],t)
    w=box(0)
    for b in reversed(u):
        w=b+t*w
    # V = Z/H
    return h,-dh/2,logpoint(t)+(w+I(-1,1))/h

vc=interval(point(c.hi)[2],point(c.lo)[2])
def basis(x):
    a,b=point(x.lo),point(x.hi)
    return interval(b[0],a[0]),interval(a[1],b[1]),(vc-interval(b[2],a[2]))/2
hc,dhc,_=basis(c)
pc=1-c*c
def part(x,f):
    y,v=P(x,Q)
    return f*y-203/B,f*v
def regular(x,f):
    h,dh,R=basis(x)
    y,v=part(x,f)
    m=(-10-y)/h
    return m,v+dh*m
def kappa(x):
    h,dh,_=basis(x)
    y,v=P(x,Q)
    return (ice-sea)*(1-x*x)*(h*v-dh*y)

def extrapolate(d,k,f):
    y,v=part(c,f)
    return y+hc*d,v+dhc*d+k/(pc*hc)
def first0(r):
    h,dh,R=basis(r)
    k=kappa(r)
    return regular(r,sea)[0]-k*R,k

def first(r):
    h,dh,R=basis(r)
    L=(sea-ice)*Q*sun(r)*h/D
    dr=-regular(r,ice)[1]/h-L*R
    m=center(r)
    u,k=first0(m)
    d=u+dr*(r-m)
    k=k+L*(r-m)
    y,v=extrapolate(d,k,sea)
    return y,v,hc*dr,d,k


def disjoint(x,a,b):
    return x.hi<box(a).lo or x.lo>box(b).hi

# forbidden (T(c),T'(c)) rectangles
bad=[(33,36,60,66),(-60,-53,-100,-80),
     ('-3.1','-2.7',41,45),('-11.8','-11.3',19,22),
     ('-9.1','-8.8',39,42)]
def safe(y,v):
    return all(disjoint(y,l,r) or disjoint(v,b,t) for l,r,b,t in bad)

def line(y,f):
    p,v=part(c,f)
    return v+(y-p)*dhc/hc

def second(z,k):
    m=k-kappa(z)
    d=regular(z,ice)[0]-m*basis(z)[2]
    return extrapolate(d,m,ice)

mid=box('.56')
hm,_,Rm=basis(mid)
def warm_test(d,k):
    return (part(mid,sea)[0]+hm*(d+k*Rm)+10).lo>0

def split(x,test,depth=0):
    if test(x):
        return 1
    if depth>32:
        show('failed on',x)
        raise ValueError(test.__name__)
    z=center(x)
    return split(interval(x,z),test,depth+1)+split(interval(z,x),test,depth+1)

def ice_end(z):
    y,v=second(z,interval(-5,0))
    return v.lo>0 and safe(y,v)

def warm_end(r):
    y,v,dy,d,k=first(r)
    if not safe(y,v):
        return False
    # At -10 only r=c on the increasing initial piece,
    # or on a final piece with k in (-5,0).
    if r.hi<=box('.43').lo:
        if dy.lo<=0:return False
    elif (y+10).lo<=0:
        if not (inside(k,-5,0) and r.lo>mid.hi and warm_test(d,k)):return False
    # At -1 either the limiting ocean, or the distant event
    if not disjoint(y,-1,-1):
        if inside(r,'.58','.65'):
            if dy.lo<=0:return False
        elif not inside(v,'49.81','49.84'):
            return False
    return True

def ocean_checks():
    for l,r,b,t in bad:
        for f in (sea,ice):
            if f==sea and box(r).hi<-10*S:continue
            if f==ice and box(l).lo>-10*S:continue
            require(disjoint(line(interval(l,r),f),b,t),'regular line')
    require(inside(line(box(-10),sea),'75.55','75.56'),'warm regular')
    require(inside(line(box(-1),sea),'57.733','57.734'),'warm regular')
    require(inside(line(box(-10),ice),'-66.943','-66.942'),'ice regular')
    # Warm continuation for r in [rmax,1]. Use decreasing d and increasing k.
    rmax=box('.99999')
    h,dh,R=basis(rmax)
    X=interval(rmax,1)
    h,dh=interval(1,h),interval(dh,-B/(2*D))
    y,v=part(X,ice)
    vel=v+(-10-y)*dh/h
    require((-vel/h-(sea-ice)*Q*sun(X)*h*R/D).hi<0,'pole derivative')
    d0=-10-part(box(1),sea)[0]
    d1,k1=first0(rmax)
    d,k=interval(d0,d1),interval(k1,0)
    require(k.lo>-5*S and warm_test(d,k) and
            extrapolate(d,k,sea)[0].hi<-10*S,'pole limit')
    split(interval(c,'.43'),lambda x:first(x)[2].lo>0)
    split(interval('.58','.65'),lambda x:first(x)[2].lo>0)
    print('polar boxes',split(interval(c,rmax),warm_end),
          split(interval(c,mid),ice_end))
    require(inside(line(box(-10),sea)+interval(-5,0)/(pc*hc),
                   '73.9','75.56'),'last sea event')
    # pole exactly at sea threshold
    a,b=map(box,['.5556818884','.5556818885'])
    def temp(x):return part(x,sea)[0]+basis(x)[0]*d0
    require(temp(a).hi<-10*S<temp(b).lo,'pole zero')
    return second(interval(a,b),0)

def propagate(x,y,v,f,end):
    e,de,h,dh=modes(x)
    p,q=part(x,f)
    y,v=y-p,v-q
    a=(1-x*x)*(v*h-y*dh)/K
    b=(1-x*x)*(y*de-v*e)/K
    e,de,h,dh=modes(end)
    p,q=part(end,f)
    return p+a*e+b*h,q+a*de+b*dh

def land_checks():
    pole=ocean_checks()
    def target(i,pair):
        l,r,b,t=bad[i]
        y,v=pair
        show(i,y,v)
        require(inside(y,l,r) and inside(v,b,t),'opposite coast')
    a,b=map(box,['-.2574','-.25737'])
    v=-line(box(-10),ice)
    def leg(x):return propagate(-c,-10,v,ice,x)
    require(leg(a)[0].hi<-S<leg(b)[0].lo,'ice to land')
    x=interval(a,b)
    target(0,propagate(x,-1,leg(x)[1],land,c))
    for i,(y,v) in enumerate([(-10,interval('73.9','75.56')),
                             (-1,interval('49.81','49.84')),
                             (-1,interval('57.733','57.734')),pole],1):
        target(i,propagate(-c,y,-v,ice,c))

if __name__=='__main__':
    land_checks()
    print('PASS: ocean and exceptional data exclusions')
