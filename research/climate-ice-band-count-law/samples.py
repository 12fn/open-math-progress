"""Independent interval validation of selected floating-point samples."""
from certify import (I,S,box,center,inside,require,Q,ice,sea,land,c,
                     modes,P,K,sun,B,D)
from check_297 import inverse
import shoot

def residual(x,s,contact):
    # x = interior land edges, sea edge, and (for contact only) Q
    q=x[-1] if contact else Q
    require(inside(q,297,298),'Q window')
    edges=x[:-1] if contact else x
    z=edges[:-1]+[c]+edges[-1:]
    n=len(edges)-1
    f=[land if s*(-1)**j==1 else ice for j in range(n+1)]+[sea,ice]
    require(z[0].lo>0 and z[-1].hi<box('.87').lo and
            all(l.hi<r.lo for l,r in zip(z,z[1:])),'edge ordering')
    basis=[modes(r) for r in z]
    part=[P(r,q) for r in z]
    u,v,d=[],[],[]
    for j,r in enumerate(z):
        e,de,h,dh=basis[j]
        p,dp=part[j]
        delta=f[j]-f[j+1]
        factor=delta*(1-r*r)/K
        u.append(factor*(p*dh-dp*h))
        v.append(factor*(p*de-dp*e))
        d.append(delta*q*sun(r)/(D*K))
    y,w=[],[]
    for j,(e,de,h,dh) in enumerate(basis):
        p,dp=part[j]
        a,b=sum(u[j:]),sum(v[:j])
        y.append(f[j]*p+a*e+b*h-203/B)
        w.append(f[j]*dp+a*de+b*dh)
    eq=f[0]*P(box(0),q)[0]+sum(u)-203/B
    variables=[i for i in range(n+2) if i!=n]
    rows=list(range(n+2)) if contact else variables
    F=[y[i]+(10 if i==n+1 else 1) for i in rows]
    J=[[(w[i] if i==j else 0)+d[j]*basis[min(i,j)][0]*basis[max(i,j)][2]
        for j in variables]+([(y[i]+203/B)/q] if contact else []) for i in rows]
    return F,J,eq,y[n],q

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def norm(v):
    return max(-v.lo,v.hi)

def verify(m,s,contact,guess):
    x=[center(box(str(v))) for v in guess]
    require(len(x)==(contact+1 if contact else m+1),'dimension')
    for k in range(2):
        F,J,*_=residual(x,s,contact)
        x=[center(t-dot(a,F)) for t,a in zip(x,inverse(J))]
    radius=S//10**17
    X=[I(t.lo-radius,t.hi+radius) for t in x]
    F=residual(x,s,contact)[0]
    _,J,eq,y,q=residual(X,s,contact)
    cols=list(zip(*J))
    for i,a in enumerate(inverse(J)):
        M=sum(norm(int(j==i)-dot(a,col)) for j,col in enumerate(cols))
        require(S*norm(dot(a,F))+radius*M<S*radius,'contraction')
    require((s*(eq+1)).lo>0 and (y+10).lo>0,'equator, sea')
    if not contact:
        require((s*(-1)**m*(y+1)).lo>0,'land coast')
    return s*(eq+1)*m*m,q

def check_sample(m,s):
    # Taylor shots give untrusted guesses only
    seeds={}
    a=shoot.branch(m,s,seeds)[0]
    seeds[0]=a,shoot.QS
    contacts=[]
    for n in (0,m,m+1):
        a,q=seeds[n]
        edges=[]
        _,_,y,_,_=shoot.land(0,s*a/(m*m),0,s,n or m,q,shoot.c,edges)
        if n:
            edges.pop()
            y=0
        r=shoot.solve(lambda r:shoot.sea(r,q,shoot.c)[0]-y,shoot.RS)
        scaled,forcing=verify(m,s,n,edges+[r]+([q] if n else []))
        if n:contacts.append(forcing)
        else:height=scaled
    lo,hi=sorted(contacts,key=lambda t:t.lo)
    require(lo.hi<Q.lo and Q.hi<hi.lo,'straddle')
    return height,(hi-lo)*m

def rounded(y):
    unit=S//10**8
    label=(y.lo+unit//2)//unit
    require(2*norm(y-I(label*unit,label*unit))<unit,'rounding')
    a,b=divmod(label,10**8)
    return f'{a}.{b:08d}'

if __name__=='__main__':
    print('m sign   m^2 delta      m times contact separation')
    for m in (40,41):
        for s in (1,-1):
            print(m,s,*map(rounded,check_sample(m,s)),flush=True)
    print('PASS: 4 critical profiles, 8 coast contacts')

