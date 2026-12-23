"""Referee's own program. Starts from the ODE right-hand sides of system (2), general (nonlinear) laws.
Jacobian by exact dual numbers; char. polynomial by exact interpolation of det(xI-J); Hurwitz determinants exact (integer Bareiss, one pass);
unstable roots by the exact Sturm/Cauchy index of P(iw), and again by mpmath roots."""
import random, math, sys
from fractions import Fraction as F
import mpmath as mp
class Du:
    def __init__(s,v,d=0): s.v=F(v); s.d=F(d)
    def __add__(s,o): o=o if isinstance(o,Du) else Du(o); return Du(s.v+o.v,s.d+o.d)
    __radd__=__add__
    def __neg__(s): return Du(-s.v,-s.d)
    def __sub__(s,o): return s+(-(o if isinstance(o,Du) else Du(o)))
    def __mul__(s,o): o=o if isinstance(o,Du) else Du(o); return Du(s.v*o.v,s.v*o.d+s.d*o.v)
    __rmul__=__mul__
    def inv(s): return Du(1/s.v,-s.d/s.v**2)
    def __truediv__(s,o): o=o if isinstance(o,Du) else Du(o); return s*o.inv()
    def __pow__(s,k): return Du(s.v**k,k*s.v**(k-1)*s.d)
def rhs(S,X):
    n=S['n']; r=X[:n]; p=X[n:]
    return [S['a'][i](p[(i-1)%n])-S['dr'][i](r[i]) for i in range(n)]+[S['k'][i](r[i])-S['dp'][i](p[i]) for i in range(n)]
def jac(S,X):
    N=len(X); cols=[]
    for j in range(N):
        v=rhs(S,[Du(x,1 if i==j else 0) for i,x in enumerate(X)])
        assert all(t.v==0 for t in v),"not steady"
        cols.append([t.d for t in v])
    return [[cols[j][i] for j in range(N)] for i in range(N)]
def gdet(M):
    M=[r[:] for r in M]; n=len(M); d=F(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            if M[i][c]:
                f=M[i][c]/M[c][c]
                for t in range(c,n):
                    if M[c][t]: M[i][t]-=f*M[c][t]
    return d
def pmul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def charp(J):   # Newton interpolation at 0..N ; ascending coefficients
    N=len(J); xs=list(range(N+1)); ys=[gdet([[(x if i==j else 0)-J[i][j] for j in range(N)] for i in range(N)]) for x in xs]
    dd=ys[:]
    for k in range(1,N+1):
        for i in range(N,k-1,-1): dd[i]=(dd[i]-dd[i-1])/(xs[i]-xs[i-k])
    P=[F(0)]
    for k in range(N,-1,-1):
        P=pmul(P,[F(-xs[k]),F(1)]); P[0]+=dd[k]
    while len(P)>N+1: assert P[-1]==0; P.pop()
    return P
def hdets(P):   # P ascending monic; leading principal minors of h_ij=c_{2i-j}
    N=len(P)-1; c=P[::-1]; den=1
    for v in c: den=den*v.denominator//math.gcd(den,v.denominator)
    ci=[int(v*den) for v in c]
    M=[[ci[2*i-j] if 0<=2*i-j<=N else 0 for j in range(1,N+1)] for i in range(1,N+1)]
    out=[];prev=1
    for t in range(N):
        out.append(F(M[t][t],den**(t+1)))
        if M[t][t]==0: # fall back: minors one by one
            H=[[c[2*i-j] if 0<=2*i-j<=N else F(0) for j in range(1,N+1)] for i in range(1,N+1)]
            return [gdet([r[:m] for r in H[:m]]) for m in range(1,N+1)]
        for i in range(t+1,N):
            for j in range(t+1,N): M[i][j]=(M[i][j]*M[t][t]-M[i][t]*M[t][j])//prev
        prev=M[t][t]
    return out
def trim(p):
    while p and p[-1]==0: p.pop()
    return p
def rhp(P):
    """N even: #left-#right = -Ind_{-inf}^{inf}(Im/Re)... computed as Cauchy index via Euclid. returns (#right,#on axis) """
    N=len(P)-1
    re=[P[k]*(-1)**(k//2) if k%2==0 else F(0) for k in range(N+1)]; im=[P[k]*(-1)**((k-1)//2) if k%2 else F(0) for k in range(N+1)]
    a,b=trim(re[:]),trim(im[:]); seq=[a,b]
    while True:
        a,b=seq[-2][:],seq[-1]
        while len(a)>=len(b):
            f=a[-1]/b[-1]; s=len(a)-len(b)
            for i,v in enumerate(b): a[i+s]-=f*v
            a.pop()
            if not a: break
        a=trim(a)
        if not a: break
        m=max(abs(x) for x in a); seq.append([-x/m for x in a])
    g=len(seq[-1])-1   # degree of gcd = roots symmetric about 0; >0 only if imaginary (or +-) roots
    sg=lambda s,e:(1 if s[-1]>0 else -1)*((-1)**(len(s)-1) if e<0 else 1)
    V=lambda e: sum(sg(u,e)!=sg(v,e) for u,v in zip(seq,seq[1:]))
    ind=V(-1)-V(1)      # Cauchy index of im/re
    # total arg change of P(iw) = pi*(L-R); index of im/re = -(L-R)
    return ind,g
def randsys(n,rng,target=None):
    """nonlinear laws, random rational steady state. a: leak+A/(1+(q/k)^h); degradation: linear, MM, or c x+e x^2; translation: linear, MM or square."""
    q=lambda lo,hi: F(rng.randint(lo,hi),rng.choice([1,2,3,5,7]))
    def inc():
        t=rng.randrange(4); c=q(1,30); e=q(1,9)
        return [lambda x:c*x, lambda x:c*x/(x+e), lambda x:c*x+e*x*x, lambda x:c*x*x][t]
    r=[q(1,9) for _ in range(n)]; p=[q(1,9) for _ in range(n)]
    dr=[inc() for _ in range(n)]; k0=[inc() for _ in range(n)]; dp0=[inc() for _ in range(n)]
    dp=[]; k=[]; a=[]
    for i in range(n):
        s=k0[i](Du(r[i])).v/dp0[i](Du(p[i])).v
        dp.append((lambda f,s:lambda x:s*f(x))(dp0[i],s)); k.append(k0[i])
        need=dr[i](Du(r[i])).v; h=rng.choice([1,2,3,4,6,8]) if target is None else target; kap=q(1,9) if target is None else p[i-1]
        z=(p[i-1]/kap)**h; fr=F(rng.randint(1,10),10); A=need*fr*(1+z); L=need-A/(1+z); assert L>=0 and A>0
        a.append((lambda A,L,kap,h:lambda x:Du(L)+Du(A)/(Du(1)+(x/kap)**h))(A,L,kap,h))
    return dict(n=n,a=a,dr=dr,k=k,dp=dp),r+p
def thresholds(a):   # own route: w_l from the roots of the odd part of Q as polynomial in w^2
    Q=[F(1)]
    for v in a: Q=pmul(Q,[v,F(1)])
    odd=[Q[k]*(-1)**((k-1)//2) for k in range(1,len(Q),2)]
    f=lambda v:mp.mpf(v.numerator)/v.denominator
    u=sorted(mp.re(t) for t in mp.polyroots([f(v) for v in odd[::-1]],maxsteps=2000,extraprec=1500))
    assert all(t>0 for t in u); w=[mp.sqrt(t) for t in u]
    return w,[abs(mp.polyval([f(v) for v in Q[::-1]],1j*x)) for x in w]
if __name__=="__main__":
    mp.mp.dps=60; rng=random.Random(20261223); f=lambda v:mp.mpf(v.numerator)/v.denominator
    stats={}
    for n in range(3,14):
        cnt=wrong=0; seen=set()
        for t in range(30 if n<9 else 14):
            S,X=randsys(n,rng,None if t%3==0 else rng.choice([2,4,8,16,64]))
            J=jac(S,X); P=charp(J); N=2*n
            a=[-J[i][i] for i in range(N)]; assert min(a)>0
            Q=[F(1)]
            for v in a: Q=pmul(Q,[v,F(1)])
            K=F(1)
            for i in range(n): K*=-J[i][n+(i-1)%n]*J[n+i][i]
            K0=-K if n%2==0 else K     # P = Q + K0 (K0<0 for even n)
            assert P==[Q[0]+K0]+Q[1:]
            D=hdets(P); w,R=thresholds(a); assert len(R)==n-1 and all(x<y for x,y in zip(R,R[1:]))
            form=f(sum(a))**n*mp.fprod(x+(-1)**l*f(K0) for l,x in enumerate(R,1))
            assert abs(f(D[-2])/form-1)<mp.mpf(10)**-25
            ind,g=rhp(P); assert g==0
            zz=mp.polyroots([f(v) for v in P[::-1]],maxsteps=3000,extraprec=1500); r=sum(mp.re(z)>0 for z in zz)
            assert ind in(N-2*r,2*r-N),(ind,r)
            assert ind==-(N-2*r)
            if n%2==0: assert (r==0)==(f(K)<f(math.prod(a))); 
            else:
                assert r==2*sum(1 for l in range(1,n,2) if R[l-1]<f(K))
                assert (r==0)==(min(D)>0)
                bad=(D[-2]>0)!=(r==0)
                pred=any(R[4*j-2]<f(K)<(R[4*j] if 4*j+1<n else mp.inf) for j in range(1,(n-1)//4+1))
                assert bad==pred; wrong+=bad
                if bad: assert r>=4 and r%4==0
                L=f(K/math.prod(a))
                if n>=5 and L<=mp.sec(3*mp.pi/(2*n))**(2*n): assert not bad
            cnt+=1; seen.add(r)
        print(n,"systems",cnt,"unstable counts",sorted(seen),"test wrong",wrong,flush=True)
