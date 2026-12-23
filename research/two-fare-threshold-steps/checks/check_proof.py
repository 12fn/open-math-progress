"""Checks every inequality and identity used in proof.md against the exact dynamic programme (dp_exact.py, 320-bit).
All results are asserted. Refuses to run under python -O. Usage: check_proof.py [quick] (needs the compiled gauge_dp: its path in the variable GAUGE_DP, or a file gauge_dp next to this one)"""
import sys,os,subprocess
if not __debug__: sys.exit("refusing to run under python -O")
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import mpmath as mp
from mpmath import mpf
import dp_exact as B
mp.mp.dps=60
def pois(k,mu):
    if k<0: return mpf(0)
    if mu==0: return mpf(1 if k==0 else 0)
    return mp.exp(-mu+k*mp.log(mu)-mp.loggamma(k+1))
class Par:
    def __init__(s,l1,l2,p1,p2):
        s.raw=(F(l1),F(l2),F(p1),F(p2)); f=lambda z:mpf(F(z).numerator)/F(z).denominator
        s.l1,s.l2=f(l1),f(l2); s.q=f(p2); s.d=f(F(p1)-F(p2)); s.L=s.l1+s.l2
        s.a=s.l2/mp.log(s.L/s.l1); s.de=1/s.a; s.x=s.l1/s.a; s.y=s.L/s.a; s.rho=s.x*mp.exp(1-s.x)
    def gp(s,n,t): return mp.exp(n*mp.log(s.y)-(s.y-1)*s.a*t)
    def gm(s,n,t): return mp.exp(n*mp.log(s.x)+(1-s.x)*s.a*t)
    def phi(s,u): return s.l1*u+s.l2*max(u,mpf(0))
EPS=mpf(10)**-45
def pi(j,b): return pois(j,j+b)-pois(j-1,j+b)
SETS=[('1','1','2','1'),('1','1','10','1'),('1','1','11/10','1'),('1','1','101','1'),('1','3','2','1'),('1','20','3','1'),('1','3/10','2','1'),('2','1','5','1'),('5','1/2','4','3')]
def S_m(p,m):
    tot=mpf(0); c=m/(p.y-1); i=1
    while True:
        v=(mpf(m)/i)*pois(m+i,p.y*i); tot+=v
        if i>c and v<mpf(10)**-30: return tot
        i+=1
def constants(p):
    assert p.x<1<p.y and abs(p.rho-p.y*mp.exp(1-p.y))<EPS and abs((p.y-p.x)-p.l2*p.de)<EPS          # (0.1)
    for b in (mpf(k)/8 for k in range(9)):                                                          # Lemma 2.1
        v=[pi(j,b) for j in range(1,60)]; assert all(v[i]+EPS>=v[i+1]>=-EPS for i in range(58))
        for j in (1,5,20): assert abs(pi(j,b)-b*(j+b)**(j-1)*mp.exp(-j-b)/mp.factorial(j))<EPS
    K=int(60*mp.log(10)/-mp.log(p.rho))+50; K=min(K,120000)                                             # Lemma 2.2
    for w in (mpf(0),mpf(1)/2,mpf(7)):
        tot=mpf(0);k=0
        while k<K:
            v=p.rho**k*pi(k,w); tot+=v; k+=1
            if k>20 and abs(v)<mpf(10)**-32: break
        assert abs(tot-mp.exp(-(1-p.x)*w))<mpf(10)**-25, (tot,mp.exp(-(1-p.x)*w))
    Sm=[S_m(p,m) for m in range(1,41)]+[S_m(p,m) for m in (60,100,200)]
    assert min(Sm)>0 and abs(Sm[-1]-1)<abs(Sm[4]-1)+mpf(1)/50                                        # tends to 1 (renewal)
    return min(Sm)
def ell_sup(p,s0): return max(1,int(mp.ceil(((p.q/p.d)*(p.L/p.l1)*p.rho/(s0*(1-p.rho)))**2/(2*mp.pi))))
def ell_sub(p): return max(1,int(mp.ceil(((p.d/p.q)*p.y/(1-p.rho))**2/(2*mp.pi))))
def series(p,f,kmin=0):
    """sum of rho^k f(k); terms have one sign and one hump, at or before kmin; stop well after it"""
    tot=mpf(0);k=0
    while True:
        v=p.rho**k*f(k); tot+=v; k+=1
        if k>kmin and abs(v)<=abs(tot)*(1-p.rho)*mpf(10)**-22: return tot
def Dsup(p,l,k,n,t): m=p.a*t+k-l; return pois(n+k-1,m)-pois(n+k,m)
def Dsub(p,l,k,n,t): m=p.a*t+k+l; return pois(n+k-1,m)-pois(n+k,m)
class Super:
    def __init__(s,p,l,s0): s.p,s.l=p,l; s.C1=p.q*mp.exp((p.y-1)*l)/s0; s.C2=p.d*mp.sqrt(2*mp.pi*l)*p.x**l
    def Pb(s,n,t): return s.C1*s.p.rho**(s.l+1)*series(s.p,lambda k:Dsup(s.p,s.l,k+s.l+1,n,t),(n+s.l-s.p.y*s.p.a*t)/(s.p.y-1)+5)
    def Hb(s,n,t): return -s.C2*Dsup(s.p,s.l,s.l,n,t)
    def u(s,n,t): return s.p.gp(n,t)*s.Pb(n,t) if s.p.a*t<=n+s.l else -s.p.gm(n,t)*s.Hb(n,t)
class Sub:
    def __init__(s,p,l): s.p,s.l=p,l; s.C1=p.d*mp.exp((1-p.x)*l); s.C2=p.q*mp.sqrt(2*mp.pi*l)*mp.exp(-(p.y-1)*l)/p.y
    def P(s,n,t): return s.C2*Dsub(s.p,s.l,0,n,t)
    def H(s,n,t): return -s.C1*series(s.p,lambda k:Dsub(s.p,s.l,k,n,t))
    def u(s,n,t): return s.p.gp(n,t)*s.P(n,t) if s.p.a*t<=n-s.l else -s.p.gm(n,t)*s.H(n,t)
def check_bounds(p,s0,T,U,N):
    lu,ls=ell_sup(p,s0),ell_sub(p); up,lo=Super(p,lu,s0),Sub(p,ls); tol=mpf(10)**-15
    for n in range(1,N+1): assert p.de*(n-ls)<=T[n]<=p.de*(n+lu)                                       # Prop 2.4, 2.5
    doup,dolo=lu<=600,ls<=600                       # beyond that the series have too many terms for this program
    for n in (1,2,3,7,20):
        if doup: assert up.u(n,mpf(0))>=p.q*(1-tol)                                                    # initial data
        if dolo: assert lo.u(n,mpf(0))<=p.q*(1+tol)
        for b in (mpf(1)/50,mpf(1)/2,mpf(49)/50):                                                      # cell inequalities
            if doup:
                t=(n-1+lu+b)/p.a; E=p.gm(n,t)/p.gp(n,t); assert abs(E-mp.exp(p.l2*(t-p.de*n)))<=mpf(10)**-40*(1+E)
                assert -up.Pb(n-1,t)<=E*up.Hb(n-1,t)*(1+tol)
            if dolo:
                m=n+ls; t=(m-1-ls+b)/p.a; E=p.gm(m,t)/p.gp(m,t); assert -lo.P(m-1,t)*(1+tol)>=E*lo.H(m-1,t)
    for t in (mpf(0),p.de/2,3*p.de,20*p.de,lu*p.de,(lu+5)*p.de,2*lu*p.de+1):                           # boundary n=0
        if doup: assert up.u(0,t)>=-p.d*(1+tol)
        if dolo and t<80*p.de: assert abs(lo.u(0,t)+p.d)<p.d*mpf(10)**-14, lo.u(0,t)
    for m in U:                                                                                       # sandwich against the exact programme
        t=T[m]
        for n in sorted({1,m//2,m-1,m+1,m+5,N}):
            if 1<=n<=N:
                v=U[m][n]
                if doup: assert v<=up.u(n,t)+abs(v)*tol,(m,n)
                if dolo: assert lo.u(n,t)<=v+abs(v)*tol,(m,n)
    if not(doup and dolo): print("   (next set: explicit",*(["super"] if not doup else []),*(["sub"] if not dolo else []),"solution not evaluated: l > 600; only its conclusion on T_n is checked)")
    return lu,ls
def moments(p,m,t,u,N):
    # states n > N: V is concave in n, so u_N <= u_n <= q, and the omitted sum lies in [far*u_N/q, far]
    far=p.q*mp.exp((p.y-1)*p.a*t)*p.y**-N*((N-p.a*t)/(p.y-1)+p.y/(p.y-1)**2)
    Qp=sum((n-p.a*t)*u[n]/p.gp(n,t) for n in range(m+1,N+1)); Qm=sum((p.a*t-n)*(-u[n])/p.gm(n,t) for n in range(0,m))
    lo,hi=Qp+far*u[N]/p.q,Qp+far; assert N>p.a*t and lo<=hi<lo*(1+mpf(10)**-6),(lo,hi); return lo,hi,Qm
def check_wave(p):
    """Section 6.1: the explicit limit wave solves the equation; slope constant 2aD."""
    D=(1-p.a/p.L)/p.l2; assert abs(D-p.a*mp.quad(lambda v:(p.de-v)*mp.exp(-p.l2*v),[0,p.de]))<mpf(10)**-30
    M=400; h=float(p.de)/M; import numpy as np, math
    a,l2,de=map(float,(p.a,p.l2,p.de)); K=60; psi=np.zeros(K*M+1)
    # exact exponential integrator with trapezoidal source
    f=lambda r: a*math.exp(-l2*r)*(de-r) if r<=de else 0.0
    for i in range(K*M):
        r=i*h; g0=f(r)-(a*psi[i-M] if i>=M else 0); g1=f(r+h)-(a*psi[i+1-M] if i+1>=M else 0); e=math.exp(a*h)
        psi[i+1]=(e*(psi[i]+h*g0/2)+h*g1/2)
        if r+h>=2*de: # project on the first integral psi(r)=a int psi + D (removes the unstable constant mode)
            w=psi[i+2-M:i+1].sum()+psi[i+1-M]/2; psi[i+1]=(a*h*w+float(D))/(1-a*h/2)
    slope=(psi[K*M]-psi[(K-10)*M])/(10*de); want=float(2*p.a*D); assert abs(slope/want-1)<2e-3,(slope,want)
def main():
    quick='quick' in sys.argv; N=40 if quick else 60; here=os.path.dirname(os.path.abspath(__file__))
    for raw in SETS:
        p=Par(*raw); s0=constants(p); check_wave(p)
        ms=[1,2,5,12,25,N-12]; B.set_precision(320,44); T,U=B.run(*raw,N,keep=ms); O=mpf(B.ONE)
        T=[mpf(z)/O for z in T]; U={m:[mpf(v)/O for v in U[m]] for m in U}
        lu,ls=check_bounds(p,s0,T,U,N)
        print(raw,"min S_m (m<=40,60,100,200) = %.4f"%s0,"l_up",lu,"l_low",ls,"| max|T_n-delta n|/delta over n<=%d: %.3f"%(N,max(abs(T[n]-p.de*n) for n in range(1,N+1))/p.de),flush=True)
        # program A against program B: T_n
        NN=150 if not quick else 40
        if p.rho**(NN+150)<mpf(10)**-40: B.set_precision(1000,110); print('    program B at 1000 bits, order 110')
        else: B.set_precision(320,44)
        O=mpf(B.ONE)
        TB,UB=B.run(*raw,NN+150,keep=[NN]) if not quick else (None,None)
        if TB:
            o=subprocess.run([os.environ.get('GAUGE_DP',here+'/gauge_dp'),*[repr(float(F(z))) for z in raw],str(NN)],capture_output=True,text=True,check=True).stdout.split('\n')
            A=[s.split() for s in o if s]
            err=max(abs(mpf(A[n-1][1])-mpf(TB[n])/O) for n in range(1,NN+1)); assert err<mpf(10)**-12,err
            t=mpf(TB[NN])/O; Qlo,Qhi,Qm=moments(p,NN,t,[mpf(v)/O for v in UB[NN]],NN+150)
            assert abs(Qm/mpf(A[NN-1][5])-1)<1e-9 and Qlo*(1-mpf(10)**-9)<=mpf(A[NN-1][4])<=Qhi*(1+mpf(10)**-9),(Qlo,Qhi,Qm,A[NN-1])
            print("    A and B agree on T_1..T_%d to %.1e; Q-(T_n) to %.1e; Q+ of A in B's bracket of relative width %.1e"%(NN,err,abs(Qm/mpf(A[NN-1][5])-1),Qhi/Qlo-1),"width-delta at n=%d: %.3e"%(NN,mpf(TB[NN])/O-mpf(TB[NN-1])/O-p.de),flush=True)
    B.set_precision(320,44); O=mpf(B.ONE)
    # Theorem 3, inequality (7.1), and the comparison used for d -> infinity
    def Ts(l1,l2,r,n): T,_=B.run(l1,l2,str(F(r)+1),'1',n); return [mpf(z)/O for z in T]
    for l1,l2 in (('1','1'),('1','3'),('2','1')):
        L=mpf(F(l1).numerator)/F(l1).denominator+mpf(F(l2).numerator)/F(l2).denominator; l1f=mpf(F(l1).numerator)/F(l1).denominator
        ds=['1/100','1/10','1/2','9/10','1','3','30','1000']; tab={d:Ts(l1,l2,d,40) for d in ds}
        for i in range(len(ds)):
            for j in range(i+1,len(ds)):
                dp,d=[mpf(F(z).numerator)/F(z).denominator for z in (ds[i],ds[j])]
                lo,hi=mpf(0),mpf(60)
                for _ in range(120):
                    mid=(lo+hi)/2
                    if mp.exp(-L*mid)-l1f*dp*mid>dp/d: lo=mid
                    else: hi=mid
                assert lo>0 and all(tab[ds[i]][n]>=tab[ds[j]][n]+lo for n in range(1,41)),(l1,l2,ds[i],ds[j],lo)
        big=Ts(l1,l2,10**12,43)
        assert all(big[n+3]<=tab['1'][n]+mpf(1)/2 for n in range(1,41))
    print("inequality (7.1) and the d->infinity comparison (m=3, eps=1/2, d=1e12) hold for n<=40")
    print("ALL CHECKS PASSED")
main()
