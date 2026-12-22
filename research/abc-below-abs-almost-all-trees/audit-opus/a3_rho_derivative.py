"""mu = -d/ds log rho(s) at 0, by solving the MARKED critical system numerically at s=+-e (no use of eq. (6)-(7) of proof.md).
Unlabelled: marked coefficients Y_j[n](hs) at each needed h computed by direct recursion.  Labelled: closed fixed point."""
from mpmath import mp, mpf, sqrt, exp, matrix, findroot, log, factorial
import sys
mp.dps=30
def f(i,j): return sqrt(mpf(i+j-2)/(i*j))-sqrt(mpf(i+j-2)/(i+j))
def planted(d,s,N):
    """Y[j][n] marked at s for n<=N; needs Y at 2s,3s.. of sizes N/2,.."""
    w=[[exp(s*f(i,j)) if i and j and i+j>1 else mpf(0) for j in range(d+1)] for i in range(d+1)]
    H={h:planted(d,h*s,N//h) for h in range(2,min(d-1,N)+1) if N//h>=1}
    Y=[[mpf(0)]*(N+1) for _ in range(d+1)]
    # for each root degree i: e_i[r][n]=[z^r x^n]E_i, r e_r = sum_h e_{r-h} * L_{i,h}, L_{i,h}(x)=sum_j e^{hs w}Y_j(x^h,hs)
    e=[[[mpf(0)]*(N+1) for r in range(i)] for i in range(d+1)]
    for i in range(1,d+1): e[i][0][0]=mpf(1)
    L=[[[mpf(0)]*(N+1) for h in range(d+1)] for i in range(d+1)]
    for i in range(1,d+1):
        for h in range(2,i):
            if h in H:
                for m in range(1,N//h+1): L[i][h][h*m]=sum(w[i][j]**h*H[h][j][m] for j in range(1,d+1))
    for n in range(0,N):
        for i in range(1,d+1):
            if n: 
                for r in range(1,i):
                    if r<=n: e[i][r][n]=sum(e[i][r-h][n-k]*L[i][h][k] for h in range(1,r+1) for k in range(h,n+1,h) if (e[i][r-h][n-k]!=0))/r
            Y[i][n+1]=e[i][i-1][n]
        for i in range(1,d+1): L[i][1][n+1]=sum(w[i][j]*Y[j][n+1] for j in range(1,d+1))
    return Y
def crit(d,s,lab,N,guess):
    H={} if lab else {h:planted(d,h*s,N//h) for h in range(2,d)}
    w=[[exp(s*f(i,j)) if i and j and i+j>1 else mpf(0) for j in range(d+1)] for i in range(d+1)]
    def Fmap(x,y):
        out=[];
        jac=matrix(d,d)
        for i in range(1,d+1):
            L=[mpf(0)]*(d+1); L[1]=sum(w[i][j]*y[j-1] for j in range(1,d+1))
            for h in H:
                if h<i: 
                    L[h]=sum(w[i][j]**h*sum(H[h][j][m]*x**(h*m) for m in range(1,len(H[h][j]))) for j in range(1,d+1))
            e=[mpf(1)]
            for r in range(1,i): e.append(sum(e[r-h]*L[h] for h in range(1,r+1))/r)
            out.append(x*e[i-1])
            if i>1:
                for j in range(1,d+1): jac[i-1,j-1]=x*e[i-2]*w[i][j]
        return out,jac
    def spectral(x):
        y=[mpf(0)]*d
        y=list(guess[1])
        return y
    # Solve y=F(x,y), det(I-J)=0 via Newton on (x,y) using left/right eigenvector: use bordered system with unknown v: (I-J)v=0,sum v=1
    def eqs(*u):
        x=u[0];y=u[1:d+1];v=u[d+1:]
        F,J=Fmap(x,y)
        r=[F[i]-y[i] for i in range(d)]
        r+=[sum(J[i,j]*v[j] for j in range(d))-v[i] for i in range(d)]
        r.append(sum(v)-1)
        return r
    return eqs,Fmap
def solve(d,s,lab,N,start):
    eqs,Fmap=crit(d,s,lab,N,start)
    u=matrix(start)
    n=len(start)
    for it in range(12):
        r=eqs(*u); 
        err=max(abs(a) for a in r)
        if err<mpf(10)**(-26): break
        J=matrix(n,n); h=mpf(10)**-14
        for k in range(n):
            up=u.copy(); up[k]+=h; um=u.copy(); um[k]-=h
            a=eqs(*up);b=eqs(*um)
            for i in range(n): J[i,k]=(a[i]-b[i])/(2*h)
        u=u-mp.lu_solve(J,matrix(r))
    return u
def start(d,lab,x,t,N):
    P={}
    if not lab:
        Y=planted(d,mpf(0),N//2)
        for h in range(2,d): P[h]=sum(sum(Y[j][m] for j in range(1,d+1))*x**(h*m) for m in range(1,N//2+1))
    P[1]=t
    e=[mpf(1)]
    for r in range(1,d): e.append(sum(e[r-h]*P.get(h,0) for h in range(1,r+1))/r)
    y=[x*v for v in e]; v=[mpf(0)]+y[:-1]; s=sum(v)
    return [x]+y+[a/s for a in v]
if __name__=='__main__':
    eps=mpf(10)**-5
    for name,d,lab,x,t in [('L4',4,1,'0.375894052078','1.07861688850'),('U4',4,0,'0.355181742314','1.1174207009'),
                           ('L12~LA',12,1,'0.367879441','1.0'),('L15~LA',15,1,'0.367879441','1.0'),('U10',10,0,'0.338322','1.0'),('U13~UA',13,0,'0.338321857','1.0')]:
        N=60 if d==4 else 40
        st=start(d,lab,mpf(x),mpf(t),N)
        r={}
        for s in (0,eps,-eps,2*eps,-2*eps): r[s]=solve(d,mpf(s),lab,N,st)[0]
        g=lambda e:-(log(r[e])-log(r[-e]))/(2*e)
        mu=(4*g(eps)-g(2*eps))/3
        v=-(log(r[eps])+log(r[-eps])-2*log(r[0]))/eps**2
        print(name,'rho',mp.nstr(r[0],16),'mu',mp.nstr(mu,14),'variance slope',mp.nstr(v,10),flush=True)
