"""Numerical test (evidence only) of every inequality in shoes-every-n.md, Section 10e, 0<s<=1/50."""
import sys
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
from mpmath import mp,mpf
mp.dps=40
def phi(s,a): e=-mp.expm1(-s*mp.sqrt(a)); return e*e
for s in [mpf(1)/50,mpf(1)/70,mpf(1)/200,mpf(1)/1000]:
    q=1/(1+s);x=s*q;lam=mp.log(1+s);M1=int(1/(5*s*s)); top=min(M1,int(30/s))
    W=lambda k:x*q**k*k*((k+1)*q*(1-q**k)+k*(q-q**k)); F=lambda K:(1-q**(K+1))**2
    C=[W(0)]
    for k in range(1,4): C.append(C[-1]+W(k))
    S=[mpf(0)]
    for i in range(1,7): S.append(S[-1]+phi(s,i))
    X=x*x
    assert abs(C[1]-2*X*q*q)<1e-30 and abs(C[2]-C[1]-2*X*q**3*(5+3*q))<1e-30 and abs(C[3]-C[2]-3*X*q**4*(7+7*q+4*q*q))<1e-30
    assert abs(6*F(3)-C[3]-X*(6+12*q+16*q**2+14*q**3-9*q**4-9*q**5-6*q**6))<1e-30
    assert 6*F(3)-C[3]>=24*q**3*X and 24*q**5>21
    for N,K,lim in ((1,1,'1.0404'),(2,1,'3.13'),(3,1,'6.25'),(3,2,'6.25'),(6,2,'21.9')): assert N*F(K)-C[K]>mpf(lim)*X and S[N]<=mpf(lim)*X
    b=6*F(3)-C[3]-S[6]; assert b>0
    Cc=C[3];Ss=S[6];mn=(9,9,9); acc=0
    for M in range(3,top):
        # here b=b_M, Cc=C_M, Ss=S*(M(M-1))
        v1=mp.exp(-s*mp.sqrt(M*M+mpf(1)/2));u1=q**(M+1)
        S2=Ss+2*M*(1-v1)**2; a=M*(M+1)*F(M)-Cc-S2
        assert abs(a-b-2*M*((1-u1)**2-(1-v1)**2))<1e-25
        if s*(M+1)<=mpf(11)/6: assert a>=b
        m=M+1;e=x*u1*m*(3*(1-u1)-x*(1-2*u1)-2*m*x)
        Cn=Cc+W(m); bn=m*(m-1)*F(m)-Cn-S2
        assert abs(e-(W(m)-m*(m-1)*(F(m)-F(m-1))))<1e-25 and abs(a-bn-e)<1e-25
        t=s*m; low=(1-u1)*(m-5+2*t)+u1*t*(2*m-1-mpf('2.06')*max(1,t*t/4))-4*t*t
        if t<=1/(5*s): assert bn-b>=u1*s*low>0
        if 1<=t<=mpf(11)/6: assert bn-b>=mpf('0.11')
        if t>mpf(11)/6: assert bn>mpf('4.4') and e>-mpf('1.09')
        assert a>0 and bn>0
        mn=(min(mn[0],a/b),min(mn[1],low/t),min(mn[2],(bn-b)/(u1*s*low)))
        b,Cc,Ss=bn,Cn,S2
    T=mpf(1)/2+(1+s)/(2+s)-1/(1+s)-s*s/2;t0=1/(6*s);assert T>=s and 4*mp.exp(-t0)*(1+t0)<=T and s*(M1-1)>=t0
    print("s",mp.nstr(s,4),"M to",top,"OK: min a/b",mp.nstr(mn[0],4),"min bound/tau",mp.nstr(mn[1],4),"min increment/bound",mp.nstr(mn[2],4))
