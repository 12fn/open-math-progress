"""Untrusted search for symmetric profiles at Q=297. No dependencies."""
from math import sin,pi
B=2.09
D=.208*B
coast=sin(pi/8)
def polynomial(f):
    b=-.716*297*f/(B+6*D)
    return (1.239*297*f-203+2*D*b)/B,b
polys=[polynomial(f) for f in [.4,.7,.94]]
def series(start):
    f=[1.]
    for i in range(start,1200,2):
        f.append(f[-1]*(i*(i+1)+B/D)/((i+1)*(i+2)))
    return f
e,o=series(0),series(1)
h=[1.]
for i in range(100):
    h.append(h[-1]*(i*(i+1)+B/D)/(i+1)**2)
def value(p,x):
    y=0.
    for a in reversed(p):y=a+x*y
    return y
def modes(x):
    n=18 if x<.3 else 32 if x<.5 else 90 if x<.8 else 601
    s=x*x
    return value(e[:n],s),x*value(o[:n],s)
def both(x):
    u,v=modes(x)
    if x==0:return 1.,0.,0.,1.
    de,do=0.,0.
    for i in range(len(e)-1,0,-1):
        de=2*i*e[i]+de*x*x
        do=(2*i+1)*o[i]+do*x*x
    return u,v,de*x,1+do*x*x
def prop(a,b,m,x):
    u,v,w,z=both(x)
    c,d=polys[m]
    return c+d*x*x+a*u+b*v,2*d*x+a*w+b*z
def reset(y,dy,m,x):
    u,v,w,z=both(x)
    c,d=polys[m]
    r,s=y-c-d*x*x,dy-2*d*x
    return (r*z-s*v)/(u*z-w*v),(s*u-r*w)/(u*z-w*v)
def shoot(t):
    x=0.
    y,dy=t,0.
    edges=[]
    for end,level,warm in [(coast,-1,1),(.95,-10,2)]:
        m=warm if y>level else 0
        for steps in range(40):
            a,b=reset(y,dy,m,x)
            c,d=polys[m]
            def diff(r):
                u,v=modes(r)
                return c+d*r*r+a*u+b*v-level
            l=x
            for i in range(1,51):
                r=x+(end-x)*i/50
                if (diff(r)>0)!=bool(m):break
                l=r
            else:
                if warm==1:
                    x=end
                    y,dy=prop(a,b,m,x)
                    break
                # pole mode decomposed at zero
                return b*value(h,.5)+.5*a*value([j*h[j] for j in range(1,len(h))],.5),edges
            for _ in range(48):
                s=(l+r)/2
                if (diff(s)>0)==bool(m):l=s
                else:r=s
            x=(l+r)/2
            edges.append(x)
            y,dy=prop(a,b,m,x)
            m=warm-m
        else:return 1.e10,edges
def search():
    last=-95.
    f=shoot(last)[0]
    for t in (list(range(-94,-3))+[-3+i*.025 for i in range(201)]+list(range(3,71))):
        g=shoot(t)[0]
        if g*f<0:
            l,r=last,t
            for _ in range(50):
                s=(l+r)/2
                if shoot(s)[0]*g>0:r=s
                else:l=s
            res,E=shoot(s)
            if abs(res)<1.e-5:yield s,E
        last,f=t,g
if __name__=='__main__':
    for t,E in search():print(t,*E,flush=True)
