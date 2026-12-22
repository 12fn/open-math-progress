"""Referee's independent numerics (mpmath only; nothing imported from the author)."""
from mpmath import mp, mpf, matrix, lu_solve, eig, det, svd_r, sqrt, norm, inf
import random
mp.dps=50
def f(u,F):
    n=len(u); return [u[i-1]*(u[(i+1)%n]-u[i-2])-u[i]+F for i in range(n)]
def jac(u):
    n=len(u); M=matrix(n,n)
    for i in range(n):
        M[i,(i-1)%n]+=u[(i+1)%n]-u[i-2]
        M[i,(i+1)%n]+=u[i-1]; M[i,(i-2)%n]-=u[i-1]; M[i,i]-=1
    return M
def newton(u,F,it=60,tol=mpf(10)**-42):
    u=[mpf(a) for a in u]
    for _ in range(it):
        d=lu_solve(jac(u),matrix([-a for a in f(u,F)]))
        u=[a+b for a,b in zip(u,d)]
        m=max(abs(b) for b in d)
        if m<tol*(1+max(map(abs,u))): return u
        if m>1e12: return None
    return None
def ev(u): return sorted(eig(jac(u),left=False,right=False),key=lambda z:abs(z))
def shift(u,k=1): return u[k:]+u[:k]
def dist(a,b): return max(abs(x-y) for x,y in zip(a,b))
def nul(A):   # null vector by inverse iteration on perturbed matrix
    n=A.rows; B=A+mpf(10)**-25*mp.eye(n); x=matrix([mpf(random.random()) for _ in range(n)])
    for _ in range(6): x=lu_solve(B,x); x=x/norm(x)
    return x
def odd(u,k):  # odd (twisted) and even block of size k of Jacobian at k-periodic state repeated twice
    J=jac(list(u[:k])*2)
    E=matrix(k,k);O=matrix(k,k)
    for i in range(k):
        for j in range(k): E[i,j]=J[i,j]+J[i,j+k]; O[i,j]=J[i,j]-J[i,j+k]
    return E,O
def B2(a,b):  # symmetric second derivative form
    a=list(a); b=list(b)  # mpmath matrices return 0 for negative indices
    n=len(a); return matrix([a[i-1]*(b[(i+1)%n]-b[i-2])+b[i-1]*(a[(i+1)%n]-a[i-2]) for i in range(n)])
def normal_form(u):
    """dy/dt = al*mu*y + be*y^3, null vector scaled |V|^2=2; standard bordered (Kuznetsov) formulas."""
    A=jac(u); n=len(u)
    q=nul(A)*sqrt(2); p=nul(A.T); p=p/(p.T*q)[0]
    def solve(b): # bordered: result orthogonal to p
        M=matrix(n+1,n+1)
        for i in range(n):
            for j in range(n): M[i,j]=A[i,j]
            M[i,n]=q[i]; M[n,i]=p[i]
        return lu_solve(M,matrix(list(b)+[0]))[:n]
    w=solve(-B2(q,q)/2); r=solve(matrix([-1]*n))
    quad=(p.T*B2(q,q))[0]/2
    return (p.T*B2(r,q))[0],(p.T*B2(w,q))[0],quad,q,p

if __name__=='__main__':
    random.seed(1)
    # start: alternating state just past -3 plus kick along the eigenvector from the source's Lemma 10 type mode
    F=mpf('-3.01'); s=sqrt(-1-2*F); a,b=(-1+s)/2,(-1-s)/2
    base=[a,b]*2; A=jac(base); lam=None
    V=nul(jac([(-1+sqrt(5))/2,(-1-sqrt(5))/2]*2))
    u=None
    for amp in ['0.05','0.1','0.2','0.3']:
        c=newton([x+mpf(amp)*v for x,v in zip(base,V)],F)
        if c and dist(c,base)>mpf('1e-3'): u=c;break
    assert u and dist(u,shift(u,2))>1e-3
    print('start F=-3.01 period-4 state',[mp.nstr(x,10) for x in u])
    # continuation, record both block determinants and unstable count
    Fs=[mpf('-3.01')-mpf(k)/100 for k in range(0,700)]
    x=mpf('-10'); 
    while x>-1e8: Fs.append(x); x*=mpf('1.02')
    prev=None; ev_sign=[]; mn=None; last=None
    for n,F in enumerate(Fs):
        # tangent predictor
        if last is not None:
            t=lu_solve(jac(u),matrix([-(F-last)]*4)); g=[p+q for p,q in zip(u,t)]
        else: g=u
        w=newton(g,F); assert w and dist(w,g)<mpf('0.25')*(1+max(map(abs,w))),F
        u=w; last=F
        E,O=odd(u,4); dE,dO=det(E),det(O)
        rel=(dE/abs(F)**3,dO/abs(F)**3)
        if prev:
            for name,i in (('even',0),('odd',1)):
                if prev[1][i]*rel[i]<=0 : print('  sign change / zero of',name,'block between',mp.nstr(prev[0],8),mp.nstr(F,8))
        prev=(F,rel)
        ev_sign.append((F,rel))
        if n in (0,50,90,200,300,350,358,359,360,361,400,699) or n%150==0 or n==len(Fs)-1:
            es=ev(u*2); print(mp.nstr(F,8),'detE,detO/|F|^3',mp.nstr(rel[0],6),mp.nstr(rel[1],6),'unstable',sum(mp.re(z)>mpf('1e-20') for z in es),'min|eig|',mp.nstr(abs(es[0]),5))
    # monotonicity of normalized dets: a tangential zero would need an interior extremum touching 0
    for i,name in ((0,'even'),(1,'odd')):
        vals=[r[i] for _,r in ev_sign]
        ext=[(mp.nstr(ev_sign[k][0],6),mp.nstr(vals[k],5)) for k in range(1,len(vals)-1) if (vals[k]-vals[k-1])*(vals[k+1]-vals[k])<0]
        print('interior extrema of normalized',name,'det:',ext)
    # refine zero by secant on odd determinant
    F0,F1=mpf('-6.5'),mpf('-6.7'); u=c
    for k in range(0,350): u=newton(u,mpf('-3.01')-mpf(k)/100)
    def h(F): return det(odd(newton(u,F),4)[1])
    h0,h1=h(F0),h(F1)
    for _ in range(12):
        F2=F1-h1*(F1-F0)/(h1-h0); F0,h0=F1,h1; F1=F2; h1=h(F1)
        if abs(F1-F0)<mpf(10)**-38: break
    print('zero eigenvalue at F =',mp.nstr(F1,40),' +33/5 =',mp.nstr(F1+mpf(33)/5,5))
    Fs=-mpf(33)/5; P=newton(u,Fs)*2
    es=ev(P); print('spectrum at -33/5:',[mp.nstr(z,8) for z in es])
    al,be,qd,q,p=normal_form(P)
    print('alpha',mp.nstr(al,25),'paper',mp.nstr(mpf(13945)/34874,25)); print('beta ',mp.nstr(be,25),'paper',mp.nstr(mpf(380903)/1285356,25)); print('quadratic coeff',mp.nstr(qd,5))
    # daughters
    for k in range(1,9):
        mu=-mpf(10)**-k; F=Fs+mu
        par=newton(P,F); am=sqrt(-mu*al/be)
        ds=[]
        for sg in (1,-1):
            d=newton([a+sg*am*b for a,b in zip(par,q)],F); assert d and dist(d,par)>am/100
            ds.append(d)
        assert dist(ds[1],shift(ds[0],4))<mpf(10)**-38
        assert min(dist(ds[0],shift(ds[0],j)) for j in range(1,8))>am/100
        S=(p.T*matrix([a-b for a,b in zip(ds[0],P)]))[0]
        ep,ed=ev(par),ev(ds[0])
        print('mu',mp.nstr(mu,3),'s^2/-mu',mp.nstr(S*S/-mu,10),'(alpha/beta',mp.nstr(al/be,10)+')','small eig parent',mp.nstr(mp.re(ep[0]),8),'/alpha mu',mp.nstr(mp.re(ep[0])/(al*mu),8),'daughter',mp.nstr(mp.re(ed[0]),8),'/-2 alpha mu',mp.nstr(mp.re(ed[0])/(-2*al*mu),8),
          'unstable dims parent/daughter',sum(mp.re(z)>0 for z in ep),sum(mp.re(z)>0 for z in ed))
    # local completeness: many random Newton starts in a ball of radius .3 around parent, both sides
    mp.dps=20
    for mu in ('-0.01','-0.001','0','0.001','0.01'):
        F=Fs+mpf(mu); par=newton(P,F,tol=mpf(10)**-13) if mu!='0' else P
        found=[]
        for _ in range(300):
            z=[a+mpf(random.uniform(-.3,.3)) for a in P]
            try: d=newton(z,F,it=80,tol=mpf(10)**-(13 if mu!='0' else 8))
            except ZeroDivisionError: continue
            if d and dist(d,P)<.3 and all(dist(d,o)>1e-5 for o in found): found.append(d)
        print('F=-6.6',mu,'distinct equilibria within 0.3 of the parent:',len(found))
