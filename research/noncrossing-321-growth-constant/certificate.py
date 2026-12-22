"""Outward bounds for the first return. Standard library, integer arithmetic."""
from fractions import Fraction as Q

N, H = 210, 350
S = 10**55
D = S//10**19

def W(x,y):
    gap = 1-x/(1-y)-y/(1-x)
    assert gap > 0
    return 1/gap

def section(z,up):
    # up = 0 rounds down, up = 1 rounds up. All stored weights in units 1/S.
    a,m = z.numerator,z.denominator
    def div(x,y):
        assert y>0
        return (x+up*(y-1))//y
    def rnd(r):
        return div(S*r.numerator,r.denominator)
    p=1-z
    # Displacements k=h-d.
    A={k:rnd((z*(k==1)+z*z/p**(2-k))*Q(2)**k) for k in range(1-N,2)}
    B={k:rnd(z**(1+max(k,0))/p*Q(2)**k) for k in range(1-N,N)}
    # Expand L=xW/(1-y), U=yW/(1-x), W=1+L+U
    # at x=2zu, y=z/(1-t/2). Last column is evaluation at t=1.
    old=high=[0]*(N+1)
    pieces=[]
    for b in range(H):
        w=[]; u=[]
        ls=ws=0
        for d in range(N+1):
            if d==N:
                ls=ws=0
            den=m-(2 if d==N else 1)*a
            one=S if b==0 and d in (0,N) else 0
            low=div(a*(2*old[d]+ls),den)
            top=div(a*((2 if d==N else 1)*(one+low+ws)+2*high[d]),den)
            val=one+low+top
            w.append(val)
            u.append(top)
            ls=div(ls+low,2)
            ws=div(ws+val,2)
        old,high=w,u
        # Remove j=0 with opposite rounding.
        sub=(S*(2*a)**b+(1-up)*(m**b-1))//m**b
        v=w.copy()
        for d in (0,N):
            v[d]=max(0,v[d]-sub)
        pieces.append(v)
    x=Q(35,100)
    rem=rnd(z*(2*z/x)**H*W(x,2*z)) if up else 0
    c=[rem]*(N+1)
    rows=[None]*N
    for h in reversed(range(H)):
        c=[div(2*a*l+m*r,2*m) for l,r in zip(pieces[h],c)]
        if h<N:
            row=[c[d]+B[h-d]+(A.get(h-d,0) if h else 0) for d in range(N)]
            bulk=(2 if h else 1)*2*z/(1-2*z)-z*(2*z)**(h+1)/p/(1-2*z)
            rows[h]=row+[c[N]+rnd(bulk)]
    return rows

def solve(rows,tail,up):
    # Eliminate states 1..N-1. The last column of rows is the full row sum.
    M=[]
    for r,t in zip(rows,tail):
        col=r[0]+(t*D+S-1)//S
        M.append([col]+r[1:-1])
    # Bounds by monotonicity of nonnegative elimination.
    for i in reversed(range(1,N)):
        pivot=S-M[i][i]
        assert pivot>0
        v=[(S*x+up*(pivot-1))//pivot for x in M[i][:i]]
        M[i]=v
        for j in range(i):
            row=M[j]
            k=row[i]
            add=up*(S-1)
            M[j]=[x+(k*y+add)//S for x,y in zip(row,v)]
    w=[S]
    for i in range(1,N):
        w.append((sum(x*y for x,y in zip(M[i],w))+up*(S-1))//S)
    return M[0][0],w

def evaluate(z):
    lo=section(z,0)
    hi=section(z,1)
    tail=[r[-1]-sum(l[:-1]) for l,r in zip(lo,hi)]
    assert min(tail)>=0
    lower,u=solve(lo,[0]*N,0)
    upper,v=solve(hi,tail,1)
    assert u[0]==S and min(u)>=0
    for h,r in enumerate(lo):
        assert sum(x*y for x,y in zip(r,u)) >= (u[h] if h else lower)*S
    # Check the infinite supersolution directly, including its transition to zero.
    assert v[0]==S and min(v)>0
    for h,r in enumerate(hi):
        assert sum(x*y for x,y in zip(r,v))+tail[h]*D <= (v[h] if h else upper)*S
    # Bound all rows h>=N by excess over a constant vector.
    assert all(x<=D+20*S*Q(4,5)**d for d,x in enumerate(v))
    X,Y=Q(35,100),Q(41,100)
    base=4*z/(1-2*z)+z*(2*z/X)**N*W(X,2*z)
    excess=2*z/(1-z)*max(v[-1]-D,0)
    excess+=sum(z/(1-z)*(2*z)**(N-d)*max(x-D,0) for d,x in enumerate(v))
    excess+=20*S*z*(2*z/Y)**N*W(Y,z/Q(3,5))
    assert base*D+excess<D
    assert lower<=upper
    return Q(lower,S),Q(upper,S)

def fixed(q,digits):
    n=q*10**digits
    assert n.denominator==1
    return ('%0*d'%(digits+1,n.numerator))[:-digits]+'.'+('%0*d'%(digits+1,n.numerator))[-digits:]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    a=Q('0.15485000383509474824221983174389360')
    b=a+Q(2,10**35)
    t=Q(1,10**21)
    data=[]
    for z in [a-t,a,b,b+t]:
        l,r=evaluate(z)
        print('z',fixed(z,35),'return minus 1, units 10^-55',int(S*(l-1)),int(S*(r-1)))
        data.append((l,r))
    assert data[1][1]<1<data[2][0]
    low=(data[1][0]-data[0][1])/t
    high=(data[3][1]-data[2][0])/t
    assert 0<low<=high
    for name,x,y,d in [('mu',1/b,1/a,32),('c',1/(b*high),1/(a*low),21)]:
        m=10**d
        print(fixed(Q(int(x*m),m),d),'<',name,'<',fixed(Q(int(y*m)+1,m),d))
        assert int(y*m)+1-int(x*m) <= (1 if name=="mu" else 22)
