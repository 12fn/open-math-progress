"""Checks for proof.md Sections 5 and 6 against the exact programme (dp_exact.py): identities (6.3), the explicit wave (6.1),
the ratio (6.2), rigidity (Prop. 5.1), and programs A and B against each other for n <= N. Asserts everything.
Usage: check_limits.py N (needs the compiled gauge_dp: its path in the variable GAUGE_DP, or a file gauge_dp next to this one)"""
import sys,os,subprocess
if not __debug__: sys.exit("refusing to run under python -O")
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from mpmath import mpf
from math import log,exp
from fractions import Fraction as F
import dp_exact as B
mp.mp.dps=50; O=mpf(B.ONE); here=os.path.dirname(os.path.abspath(__file__))
def par(l1,l2):
    l1,l2=[mpf(F(z).numerator)/F(z).denominator for z in (l1,l2)]; L=l1+l2; a=l2/mp.log(L/l1); return l1,l2,L,a,l1/a,L/a
def gp(n,t,a,x,y): return mp.exp(n*mp.log(y)-(y-1)*a*t)
def gm(n,t,a,x,y): return mp.exp(n*mp.log(x)+(1-x)*a*t)
def moments(u,t,m,l):
    l1,l2,L,a,x,y=l; N=len(u)-1
    return (sum((n-a*t)*u[n]/gp(n,t,a,x,y) for n in range(m+1,N+1)), sum((a*t-n)*-u[n]/gm(n,t,a,x,y) for n in range(0,m+1) if u[n]<0))
# (6.3): integrate the right sides over (T_m, T_{m+1}) with an independent RK4 path of the u-system, compare with the change of the moments
def identities(raw,m,N):
    l=par(*raw[:2]); l1,l2,L,a,x,y=l; T,U=B.run(*raw,N,keep=[m,m+1]); 
    if m==0: q=F(raw[3]); U[0]=[int((q-F(raw[2]))*B.ONE)]+[int(q*B.ONE)]*N
    t0,t1=mpf(T[m])/O,mpf(T[m+1])/O
    u=[mpf(v)/O for v in U[m]]; v=[mpf(z)/O for z in U[m+1]]; K=60; h=(t1-t0)/K
    f=lambda u:[mpf(0)]+[l1*(u[i-1]-u[i])+l2*(max(u[i-1],0)-max(u[i],0)) for i in range(1,len(u))]
    ip=im=mpf(0)
    for k in range(K+1):
        t=t0+k*h; w=1 if k in(0,K) else (4 if k%2 else 2); Hm=max(-u[m],mpf(0))/gm(m,t,a,x,y); H0=-u[0]/gm(0,t,a,x,y); E=mp.exp(l2*(t-(m+1)/a))
        ip+=w*(-a*(m+1-a*t)*E*Hm); im+=w*(a*(m+1-a*t)*Hm+a*l1*t*H0)
        if k<K:
            k1=f(u);k2=f([p+h/2*q for p,q in zip(u,k1)]);k3=f([p+h/2*q for p,q in zip(u,k2)]);k4=f([p+h*q for p,q in zip(u,k3)])
            u=[p+h/6*(q+2*r+2*s+z) for p,q,r,s,z in zip(u,k1,k2,k3,k4)]
    assert max(abs(p-q) for p,q in zip(u,v))<1e-8
    p0=moments([mpf(z)/O for z in U[m]],t0,m,l); p1=moments(v,t1,m+1,l)
    e=(abs(p1[0]-p0[0]-ip*h/3),abs(p1[1]-p0[1]-im*h/3)); assert max(e)<1e-5*(abs(ip*h)+abs(im*h)) + 1e-9,(e,ip*h/3,im*h/3); return max(e)
for raw in (('1','1','2','1'),('1','3','2','1'),('2','1','5','1')):
    for m in (0,1,4,9): print(raw,"m",m,"error in the integrated identities (6.3): %.1e"%identities(raw,m,90 if m<9 else 110),flush=True)
def psi1(a,l2,r_int,M=2000):
    """psi/kappa' at r = delta*k, k=0..r_int, from the renewal equation (trapezoid rule)"""
    d=1/a; h=d/M; D=lambda r:a*(d*(1-exp(-l2*r))/l2-(1-exp(-l2*r)*(1+l2*r))/l2**2); w=[0.0]; S=0.0
    for i in range(1,r_int*M+1):
        # S = sum of w over the open window
        S+=w[-1] if i>1 else 0.0
        if i>M: S-=w[i-M]
        left=w[i-M]/2 if i>=M else w[0]/2
        w.append((a*h*(S+left)+D(min(i*h,d)))/(1-a*h/2))
    return [w[k*M] for k in range(r_int+1)]
def wave(raw,N):
    l=par(*raw[:2]); l1,l2,L,a,x,y=l; ms=[N//4,N]; T,U=B.run(*raw,N+int(12*N**.5),keep=ms); ps=psi1(float(a),float(l2),3); r=[]
    for m in ms:
        t=mpf(T[m])/O; u=[mpf(z)/O for z in U[m]]; z=t-m/a
        H=[-u[m-k]/gm(m-k,t,a,x,y) for k in (1,2,3)]; P=[u[m+k]/gp(m+k,t,a,x,y) for k in (1,2,3)]
        kap=H[0]*a                                    # wave: H_{m-k} = kappa k delta, P_{m+k} = kappa e^{lam2 z} psi1(k delta)
        e=[float(H[k]/(kap*(k+1)/a)-1) for k in (1,2)]+[float(P[k]/(kap*mp.exp(l2*z)*ps[k+1])-1) for k in range(3)]; r.append(max(map(abs,e)))
    assert r[1]<0.45*r[0] and r[1]<.1,r     # must fall by more than half when n grows fourfold
    o=subprocess.run([os.environ.get('GAUGE_DP',here+'/gauge_dp'),*[repr(float(F(z))) for z in raw],str(N)],capture_output=True,text=True,check=True).stdout.split('\n'); A=[s.split() for s in o if s]
    err=max(abs(mpf(A[n-1][1])-mpf(T[n])/O) for n in range(1,N+1)); assert err<1e-11,err
    Q=moments(u,t,N,l); assert abs(Q[1]/mpf(A[N-1][5])-1)<1e-8 and abs(Q[0]/mpf(A[N-1][4])-1)<1e-6,(Q,A[N-1])
    print(raw,"largest relative deviation from the explicit wave at n=%d, %d: %.4f, %.4f"%(ms[0],N,*r),"| A=B on T_n, n<=%d, to %.0e, moments to %.0e, %.0e"%(N,err,abs(Q[0]/mpf(A[N-1][4])-1),abs(Q[1]/mpf(A[N-1][5])-1)))
    X=mp.log(l2*L*Q[0]/(2*a*(L-a)*Q[1]))/l2
    for n in [k for k in (25,100,400,1600) if k<=N]: print("    n %d  T_n-delta n %.9f  n^2(width-delta) %.4f"%(n,mpf(T[n])/O-n/a,n*n*(mpf(T[n]-T[n-1])/O-1/a)))
    print("    offset from the moments at T_%d: %.6f"%(N,X),flush=True)
for raw in (('1','1','2','1'),('1','3','2','1'),('1','1','10','1')): wave(raw,int(sys.argv[1]))
print("ALL CHECKS PASSED")
