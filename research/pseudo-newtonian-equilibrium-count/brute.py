"""Independent floating-point search from (13)-(14), for diagnostics only."""
from math import hypot

def newton(x,y,m,e):
    for _ in range(70):
        fx,fy=x,y
        xx,xy,yy=1.,0.,1.
        for mass,center in ((1-m,-m),(m,1-m)):
            d=x-center
            r=hypot(d,y)
            if r<1e-11 or r>1e6:
                return
            b=1.5*e*mass**2
            w=mass/r**3*(1-b/r**2)
            g=mass/r**5*(3-5*b/r**2)
            fx-=d*w
            fy-=y*w
            xx+=g*d*d-w
            xy+=g*d*y
            yy+=g*y*y-w
        det=xx*yy-xy*xy
        if abs(det)<1e-18:
            return
        dx=(yy*fx-xy*fy)/det
        dy=(xx*fy-xy*fx)/det
        if hypot(fx,fy)<1e-11 and hypot(dx,dy)<1e-10:
            return x,y
        x-=dx
        y-=dy

def search(m,e):
    roots=[]
    for origin,step,N in [(0,.1,20),(-m,.01,6),(1-m,.01,6),(1-m,.0025,6)]:
      for i in range(-N,N+1):
        for j in range(-N,N+1):
            r=newton(origin+i*step,j*step,m,e)
            if r and all(hypot(x-r[0],y-r[1])>1e-7 for x,y in roots):
                roots.append(r)
    axis=sorted(round(x,10) for x,y in roots if abs(y)<1e-8)
    print('mu',m,'epsilon',e,'total',len(roots),'off axis',len(roots)-len(axis),'axis',axis)

for m,e in [(.25,0),(.25,.77487606),(.25,.77487608),(.5,1/6),(.5,.35),
            (.5,.36),(.5,.4),(.5,.41),(.5,.58),(.5,.59),(.5,.87),(.5,1),
            (.1,.01),(.1,.2),(.1,.25),(.1,1),(.37,.54),(.37,.55)]:
    search(m,e)
