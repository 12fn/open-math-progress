"""Tail proof. Fit the degree-three Taylor coefficients with interval residuals."""
from models import *
from diagram import blocks

WMAX=Q(1,2**20)
M=10**8
D=3
def inverse(a):
    n=len(a)
    b=[x+[Q(int(i==j)) for j in range(n)] for i,x in enumerate(a)]
    for j in range(n):
        assert b[j][j]
        b[j]=[v/b[j][j] for v in b[j]]
        for i in range(n):
            if i!=j:b[i]=[x-b[i][j]*y for x,y in zip(b[i],b[j])]
    return [r[n:] for r in b]
def ln2():
    z=Q(1,3)
    b=2*sum(z**(2*j+1)/(2*j+1) for j in range(110))
    return B(-bound(-b),bound(b+3*z**221))
def fit(data,start,degree):
    mons=[(k,j) for k in range(degree+1) for j in range(k+1)]
    alpha=ln2()
    # coefficient of w^k n^j, where w=2^-n
    mat=[]
    y=[]
    for i in range(len(mons)):
        n=i+start;w=Q(1,2**n)
        mat.append([w**k*n**j for k,j in mons])
        rho=w*(16+Q(7*n,10))
        err=fuzz(bound(M*rho**(degree+1)/(1-rho)))
        y.append([a+err for a in data[i]])
    rows=inverse(mat)
    cf={}
    for (k,j),r in zip(mons,rows):
        # change basis n^j to log(1/w)^j
        v=O
        for _ in range(j):v=v*alpha.inv()
        r=list(map(box,r))
        cf[k,j]=[sum((a*b for a,b in zip(col,r)),Z)*v for col in zip(*y)]
        print(k,j,'first',cf[k,j][0],'max',max(x.norm() for x in cf[k,j])/S)
    return cf

# dot = w d/dw. Store value, dot and double-dot, the latter two divided by tau=w log(1/w).
def pos(a):return B(0,bound(a))
tau=pos(14*WMAX)
class Jet:
    def __init__(a,v,d,dd):a.v,a.d,a.dd=v,d,dd
    def __add__(a,b):return Jet(a.v+b.v,a.d+b.d,a.dd+b.dd)
    def __sub__(a,b):return a+(-b)
    def __neg__(a):return Jet(-a.v,-a.d,-a.dd)
    def __mul__(a,b):
        if type(b) is int:return Jet(a.v*b,a.d*b,a.dd*b)
        return Jet(a.v*b.v,a.d*b.v+a.v*b.d,a.dd*b.v+a.v*b.dd+a.d*b.d*tau*2)

def transfer(cf,iv):
    # iv encloses 1/log(1/w)
    def entry(i):
        A,B1,B2=cf[0,0][i],cf[1,0][i],cf[1,1][i]
        E=[]
        for d in range(3):
            s=B2+(B1-B2*d)*iv
            for (k,j),x in cf.items():
                if k>=2:
                    # w^(k-1) log(1/w)^(j-1) <= WMAX^(k-1) 14^j /13
                    s+=fuzz(up(x[i].norm()*(2*k)**d*14**j,13*2**(20*(k-1))))
            # k>=4, successive majorants have ratio < 1/2
            s+=fuzz(bound(2*M*8**d*30**4*WMAX**3/13))
            E.append(s)
        return Jet(A+E[0]*tau,E[1],E[2])
    return [[entry(4*i+j) for j in range(4)] for i in range(4)]

def check(iv,cf):
    (A,m,j,d),(_,n,k,_)=blocks(transfer(cf,iv))
    half=Jet(O.div(2),Z,Z)
    b=(A+d)*half
    g=A-b
    c=g*g+m*j
    a=pos(WMAX/32)
    f=a*(O-a)
    df=a*(O-a*2)
    eta=O-a*(O-a).inv()
    deta=-a*(O-a).inv()*(O-a).inv()
    # Now L,T have been divided by f
    B0,C=b.v,c.v
    db,dc=b.d*tau,c.d*tau
    L=dc-eta*C*2;T=(db-eta*B0)*2
    dl=c.dd*tau-(deta*C+eta*dc)*2
    dt=(b.dd*tau-deta*B0-eta*db)*2
    D0=L*L-C*T*T
    U=f*f-B0*B0-C;V=B0*2
    du=(f*df-B0*db)*2-dc
    R=(L*L+C*T*T)*U+L*T*V*C*2
    dr=(L*dl*2+dc*T*T+C*T*dt*2)*U+(L*L+C*T*T)*du+((L*dt+dl*T)*V*C+L*T*(db*C*2+V*dc))*2
    # W/2 = (L-bT)(b dc - 2c db)+LT f^2. Divide by tau after differentiating.
    y=B0*c.d-C*b.d*2
    dy=B0*c.dd-C*b.dd*2-db*c.d
    F=iv*(O-a).div(32) # f/tau
    W=((L-B0*T)*y+L*T*f*F)*2
    dw=((dl-db*T-B0*dt)*y+(L-B0*T)*dy+((dl*T+L*dt)*f+L*T*df*2)*F)*2
    H=(C*(R*dw-dr*W)*2+dc*R*W)*D0.inv()
    result=[C,(f-B0)*(f-B0)-C,(f+B0)*(f+B0)-C,m.v,n.v,
            (m*4+g*4-j).v,(m*4-g*4-j).v,k.v,D0,R,W,H]
    assert B0.l>f.h
    return result
def verify():
    assert Q(13,20)<Q(ln2().l,S)<=Q(ln2().h,S)<Q(7,10)
    data=read(31)
    expected=[Q(1,2**(n+5)) for n in range(45,55)]
    assert [r[2] for r in list(rows())[31]]==[a*(1-a) for a in expected]
    cf=fit(data,45,D)
    allv=[check(B(-bound(-Q(i,13*32)),bound(Q(i+1,13*32))),cf) for i in range(32)]
    for k,v,s in zip(('c','+','-','m','n','j+','j-','k','D','R','W','H'),zip(*allv),'+++--+-+----',strict=True):
        a=B(min(x.l for x in v),max(x.h for x in v))
        print(k,a)
        assert a.sign()==(1 if s=='+' else -1)
    assert WMAX/32*(1-WMAX/32)>Q(1,2**26)
    print('PASS infinite tail')
if __name__=='__main__':verify()
