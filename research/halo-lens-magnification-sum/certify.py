"""Rigorous ball computations with python-flint 0.9.0. Run without -O.
The optional argument is the working precision in bits (default 144)."""
import sys
from flint import arb as B, ctx
from functools import lru_cache
ctx.prec=int(sys.argv[1]) if len(sys.argv)>1 else 144
assert ctx.prec>=144
ctx.threads=1
if not __debug__:
    raise RuntimeError('assertions required')
models=[(2,45,59,78,'0.45'),(2.5,35,45,60,'0.35'),(3,24,31,43,'0.28')]

@lru_cache(None)
def beta(q):
    return B.pi().sqrt()*B(q).gamma()/B(q+0.5).gamma()

def F(q,r):
    z=(1-r)/(1+r)
    return beta(q)/(1+r)**B(q)*z.hypgeom_2f1(q,0.5,q+0.5)

def profile(p,d,r,order=0):
    A=d*B(p).gamma()/B.pi().sqrt()
    if p==2:
        m=(r/2).log()+F(1,r)
    else:
        m=(1/(B(p)-2)-F(p-2,r)+F(p-1,r))/(p-1)
    K=2*A*m/r**2
    vals=[A*F(p+j,r) for j in range(order+1)]
    ds=[vals[0]]
    for j in range(1,order+1):
        vals=[(p+j-1)*(b-a)/r for a,b in zip(vals,vals[1:])]
        ds.append(vals[0])
    return K,*ds

def cover(p,d,r,order=0):
    assert r>0 and d>0
    a=profile(p,d,r.lower(),order)
    b=profile(p,d,r.upper(),order)
    return [x.union(y) for x,y in zip(a,b)]

def solve(p,d,t,start,branch):
    # Newton only proposes a bracket. The two signs prove f(r)=t. Branch sign +1 if increasing, -1 if decreasing.
    x=B(start).mid()
    for j in range(20):
        K,k=profile(p,d,x)
        dx=((x*(1-K)-t)/(1+K-2*k)).mid()
        if abs(dx)<B('1e-24'):break
        x=(x-dx).mid()
        assert x>0
    a,b=x-B('1e-20'),x+B('1e-20')
    assert a>0
    for z,s in ((a,-branch),(b,branch)):
        assert s*(z*(1-profile(p,d,z)[0])-t)>0
    return a.union(b)

def f2(r,K,k,k1):
    return 2*(k-K)/r-2*k1

def point(p,d,y,start="0.001"):
    R=solve(p,d,0,4,1)
    rr=[solve(p,d,y,4,1),solve(p,d,-y,R,1),solve(p,d,-y,start,-1)]
    return (R,*rr)

def calc(p,d,y,roots):
    R,*rr=roots
    _,k,k1,k2=cover(p,d,R,2)
    g=2*(1-k)
    L=R*k1
    V=4*(g+L)/g**3
    # dotted quantities are d times the derivative wrt d
    gd=-2*(k+L/g)
    Ld=L+(k1+R*k2)*R/g
    Vd=4*(gd+Ld)/g**3-3*V*gd/g
    I=Id=B(0)
    for s,r in zip((1,-1,-1),rr):
        K,k,k1=cover(p,d,r,1)
        g=1+K-2*k
        rd=r*K/g
        gd=g-1+f2(r,K,k,k1)*rd
        I+=s*r/(g*y)
        Id+=s*(rd-r*gd/g)/(g*y)
    return V,I,Vd,Id

def band(p,lo,hi,y,bound,rel):
    # All three roots and R vary monotonically, by implicit differentiation.
    count=0
    def visit(a,b,u,v,depth=0):
        nonlocal count
        assert depth<14
        m=(a+b)/2
        w=point(p,m,y)
        V,I,_,_=calc(p,m,y,w)
        d=a.union(b)
        _,_,Vd,Id=calc(p,d,y,[x.union(z) for x,z in zip(u,v)])
        shift=B(0,1)*(b-a)/(2*d)
        diff=I-V+shift*(Id-Vd)
        if V+shift*Vd>0 and diff>bound and diff>rel*(V+shift*Vd):
            count+=1
        else:
            visit(a,m,u,w,depth+1)
            visit(m,b,w,v,depth+1)
    a,b=B(lo)/10,B(hi)/10
    visit(a,b,point(p,a,y),point(p,b,y))
    print(p,'band',lo,hi,'in tenths, verified cells',count,flush=True)

def jet(p,d,r,n):
    K,*k=cover(p,d,r,n-1)
    gs=[1+K-2*k[0]]
    for j in range(1,n):
        K=(2*k[j-1]-(j+1)*K)/r
        gs.append(K-2*k[j])
    return gs

# Terms c r^i (f')^j (f'')^k ... for q^(n) with q(f(r))=r/f'(r)
@lru_cache(None)
def terms(n):
    if n==0:return {(1,-1,0,0,0,0):1}
    out={}
    for powers,c in terms(n-1).items():
        for j,h in enumerate(powers):
            if not h:continue
            a=list(powers)
            a[1]-=1
            a[j]-=1
            if j:a[j+1]+=1
            t=tuple(a)
            out[t]=out.get(t,0)+c*h
    return out

def Q(n,r,gs):
    res=B(0)
    for ex,c in terms(n).items():
        assert not any(ex[1+len(gs):])
        t=B(c)
        for x,j in zip([r]+gs,ex):
            if j:t*=x**j
        res+=t
    return res

def critical(p,d):
    x=B('0.35')
    for j in range(12):
        g,a=jet(p,d,x,2)
        x=(x-g/a).mid()
    c=x+B(0,'1e-30')
    assert jet(p,d,c.lower(),1)[0]<0<jet(p,d,c.upper(),1)[0]
    Y=c*(cover(p,d,c)[0]-1)
    return c,Y

def folded(p,d,c,r):
    # first through fourth derivatives of (r-c) sqrt(D(r))
    js=jet(p,d,c.union(r),6)
    D=[x/((j+1)*(j+2)) for j,x in enumerate(js[1:])]
    b=D[0].sqrt()
    b1=D[1]/(2*b)
    b2=(D[2]-2*b1**2)/(2*b)
    b3=(D[3]-6*b1*b2)/(2*b)
    b4=(D[4]-8*b1*b3-6*b2**2)/(2*b)
    w=r-c
    return [b+w*b1,2*b1+w*b2,3*b2+w*b3,4*b3+w*b4]

def full(p,d,cap):
    R=solve(p,d,0,4,1)
    c,Y=critical(p,d)
    V=2*Q(1,R,jet(p,d,R,2))
    low=V
    high=V*(1+cap)
    def enclosed(x):return low<x<high

    def state(y,initial):
        rr=[solve(p,d,t,x,b) for t,x,b in zip([y,-y,-y],initial,[1,1,-1])]
        N=Nd=B(0)
        for r,s in zip(rr,[1,-1,-1]):
            gs=jet(p,d,r,2)
            N+=s*Q(0,r,gs)
            Nd+=Q(1,r,gs)
        assert enclosed(N/y)
        return y,rr,N,Nd

    a=state(Y/1024,[4,R,'1e-6'])
    y,(u,v,w),N,Nd=a
    err=abs(Q(3,v.union(u),jet(p,d,v.union(u),4)))*y*y/3
    central=-w/(y*jet(p,d,w,1)[0])
    small=V+B(0,1)*err+central.union(0)
    A=d*B(p).gamma()/B.pi().sqrt()
    H=cover(p,d,w)[0]-1
    J=-jet(p,d,w,1)[0]
    assert H>0 and J>0 and 3*A/H+2*A/J<2
    assert central>err and small<high
    b=state(Y*(1-B(2)**-16),[4,R,'0.001'])
    y,(u,v,w),N,Nd=b
    umax=solve(p,d,Y,4,1)
    pos=u.union(umax)
    mid=w.union(v)
    js=folded(p,d,c,mid)
    assert js[0]>0
    err=abs(Q(3,mid,js))*(Y-y)/6
    end=(Q(0,pos,jet(p,d,pos,1))-Q(1,c,folded(p,d,c,c))+B(0,1)*err)/y.union(Y)
    assert enclosed(end),end

    count=0
    def visit(a,b,depth=0):
        nonlocal count
        assert depth<30
        y,r,N,D=a
        z,s,M,E=b
        h=z-y
        assert h>0
        S=B(0)
        for x,t in zip(r,s):
            rr=x.union(t)
            gs=jet(p,d,rr,5)
            if 0 in gs[0]:break
            S+=abs(Q(4,rr,gs))
        else:
            err=S*h**4/384
            if all(enclosed((n+B(0,1)*err)/w) for w,n in
                   [(y,N),(y+h/3,N+h*D/3),(z-h/3,M-h*E/3),(z,M)]):
                count+=1
                return
        a1=state((y+z)/2,[s[0],r[1],r[2]])
        visit(a,a1,depth+1)
        visit(a1,b,depth+1)
    visit(a,b)
    print(p,'full range, cells',count,'Y',Y.str(14),'V',V.str(14),
          'relative cap',cap.str(8),'fold',end.str(7),flush=True)

if __name__=='__main__':
    for (p,l,m,h,t),z,lower,cap in zip(models,['0.54','0.42','0.35'],
                                     [5496,5774,5670],[5500,5780,5680]):
        d=B(m)/10
        y=B(z)
        V,I,*_=calc(p,d,y,point(p,d,y))
        assert V>0 and I>V*(1+B(lower)/10**6)
        print('p',p,'nominal y',z,'V, I, difference, percent',
              *[x.str(14) for x in (V,I,I-V,(I/V-1)*100)])
        full(p,d,B(cap)/10**6)
        d=B(l)/10+B('0.05')
        y=B(t)*13/10
        V,I,*_=calc(p,d,y,point(p,d,y))
        assert V>0 and (I-V)>B('0.011')*I
        tiny=B('0.00001')
        _,I1,_,_=calc(p,d,tiny,point(p,d,tiny,'1e-8'))
        assert (I-I1)>B('0.0104')*I
        print('near low end, I(1e-5)',I1.str(12))
        print('near low end, d, y, V, I, (I-V)/I',
              *[x.str(12) for x in (d,y,V,I,(I-V)/I)])
        band(p,l,h,B(t),B('0.002'),B('0.0018'))
