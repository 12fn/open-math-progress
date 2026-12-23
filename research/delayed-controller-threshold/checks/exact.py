"""Thresholds for beta = 2 and 3 in exact rational arithmetic, standard library only.
For a whole number beta the solution v = 1-u of v'(t) = -w v(t-1)^beta, v = 1 on [-1,0], is a polynomial
on every unit interval as long as it is positive.  With a rational gain w everything is a fraction.
  overshoot     : v(n) < 0 for some n.
  no overshoot  : Lemma 6 of proof.md with t0 = n.  v does not increase, so -v'/v <= w v(n-2)^beta / v(n) on [n-1,n].
Part 2 (decimal arithmetic, 130 digits, not a proof) tests the statements of crossing-time.md.
Written for this page; shares no code with the other programs.   usage: exact.py | exact.py BETA LOW HIGH"""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext
E_UP=Q(2718281829,10**9)                                  # larger than e

def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def power(p,b):
    r=p
    for _ in range(b-1): r=mul(r,p)
    return r
def integral(p,one): return [0*one]+[c/(one*(k+1)) for k,c in enumerate(p)]
def value(p,x):
    s=0*x
    for c in reversed(p): s=s*x+c
    return s
def intpoly(p):
    """polynomial with Fraction coefficients as integers over one denominator (much faster to multiply)"""
    d=1
    for c in p: d=max(d,c.denominator) if d%c.denominator==0 else d*c.denominator//gcd(d,c.denominator)
    return [int(c*d) for c in p],d
from math import gcd
def step(p,b,w):
    """next unit interval: p(1) - w * integral of p^b"""
    n,d=intpoly(p); f=power(n,b); db=d**b
    r=[-w*Q(c,db*(k+1)) for k,c in enumerate(f)]
    return [sum(p)]+r
def decide(b,w,nmax=9):
    """+1 overshoot, -1 no overshoot, both proved; 0 undecided"""
    p=[Q(1),-w]; v=[Q(1),1-w]
    for n in range(1,nmax):
        if v[n]<0: return 1,n
        if v[n]==0: return 1,n
        if n>=2 and w*v[n-2]**b<=v[n] and E_UP*w*v[n-1]**(b-1)<1: return -1,n
        p=step(p,b,w); v.append(sum(p))
    return 0,nmax
def bracket(b,lo,hi):
    r=[decide(b,Q(lo)),decide(b,Q(hi))]
    if r[0][0]!=-1: print('REJECTED: g(%d) >= %s is false or not proved (gain %s: %s)'%(b,lo,lo,{1:'overshoots',0:'undecided'}[r[0][0]])); return False
    if r[1][0]!=1: print('REJECTED: g(%d) < %s is false or not proved (gain %s: %s)'%(b,hi,hi,{-1:'does not overshoot',0:'undecided'}[r[1][0]])); return False
    print('proved exactly: %s <= g(%d) < %s   (decided at t = %d and t = %d)'%(lo,b,hi,r[0][1],r[1][1]),flush=True); return True

# ---------------------------------------------------------------- part 2
def units(b,w,n):
    P=[[D(1),-w]]
    while len(P)<n and sum(P[-1])>0:
        P.append([sum(P[-1])]+[-w*c for c in integral(power(P[-1],b),D(1))[1:]])
    return P
def crossing(b,g,deltas):
    G=units(b,g,8 if b==2 else 6); n=len(G)
    S=[[D(0),D(1)]]                                       # sensitivity sigma: sigma = t on [0,1]
    for k in range(n-1):
        f=power(G[k],b); h=mul(power(G[k],b-1) if b>1 else [D(1)],S[k]); m=max(len(f),len(h))
        f=f+[D(0)]*(m-len(f)); h=h+[D(0)]*(m-len(h))
        S.append([sum(S[k])]+integral([x-g*b*y for x,y in zip(f,h)],D(1))[1:])
    c=sum(S[-2]); last=D(0)                               # rho = sigma/|v'| must not decrease
    for k in range(n-2):
        for i in range(1,17):
            x=D(i)/16; vd=g*(D(1) if k==0 else value(G[k-1],x)**b); rho=value(S[k],x)/vd
            assert rho>last,(b,k,i); last=rho
    print('beta %d: limit of sigma = c = %.10f, 1/g = %.6f, rho increasing at all sample times'%(b,c,1/g)); assert 0<c<=1/g
    err=[]
    for e in deltas:
        d=D(10)**-e; W=units(b,g+d,12); m=len(W)-1; lo,hi=D(0),D(1); assert sum(W[-1])<=0
        for _ in range(300):
            x=(lo+hi)/2
            if value(W[-1],x)>0: lo=x
            else: hi=x
        r=value(G[m],lo)/d; err.append(abs(r/c-1)); print('   w = g + 1e-%d: T* = %.6f, v_g(T*)/(w-g) = %.10f'%(e,m+lo,r))
    assert err[-1]<D('1e-8') and all(y<x or x<D('1e-15') for x,y in zip(err,err[1:]))
def remark(b,g,deltas):
    """T*(w) against Phi^-1(log 1/(w-g)), Phi(t) = f(t) + sum b^-j log(q(t+j)/w), f = -log v_g; the tail uses q(t+1) ~ b q(t)"""
    G=units(b,g,9 if b==2 else 6); n0=len(G)-1
    while sum(G[n0])<D(10)**-85: n0-=1                    # v_g is reliable down to about 1e-85 here; times up to n0+1
    def v(t):
        k=int(t); return value(G[k],t-k)
    def Phi(t):
        s=-v(t).ln(); j=0
        while t+j+1<n0+1: j+=1; s+=(v(t+j-1)**b/v(t+j)).ln()/D(b)**j
        last=(v(t+j-1)**b/v(t+j)).ln()
        return s+D(b)**-j*(last/(b-1)+D(b).ln()*b/D(b-1)**2)
    out=[]
    for e in deltas:
        W=units(b,g+D(10)**-e,14); m=len(W)-1; lo,hi=D(0),D(1); assert sum(W[-1])<=0
        for _ in range(60):
            x=(lo+hi)/2
            if value(W[-1],x)>0: lo=x
            else: hi=x
        T=m+lo; target=e*D(10).ln(); shift=0; a,c=D(n0-1),D(n0)      # Phi(t+1) = b Phi(t)
        while target<Phi(D(n0-1)): target*=b; shift-=1
        while target>Phi(D(n0)): target/=b; shift+=1
        for _ in range(60):
            x=(a+c)/2
            if Phi(x)<target: a=x
            else: c=x
        a+=shift
        out.append(T-a); print('   w = g + 1e-%d: T* = %.6f, explicit formula %.6f, difference %+.6f'%(e,T,a,T-a))
    assert abs(out[-1])<D('0.08') and all(abs(y)<abs(x) for x,y in zip(out,out[1:]))
def threshold(b,digits=100):
    lo,hi=D(1)/2,D(b)/(b+1)
    while hi-lo>D(10)**-digits:
        w=(lo+hi)/2; v=[D(1)]; p=[D(1),-w]; s=0
        while not s:
            v.append(sum(p))
            if v[-1]<=0: s=1
            elif len(v)>2 and w*v[-3]**b<=v[-1] and 3*w*v[-2]**(b-1)<1: s=-1
            else: p=[v[-1]]+[-w*c for c in integral(power(p,b),D(1))[1:]]
        if s>0: hi=w
        else: lo=w
    return (lo+hi)/2

if __name__=='__main__':
    if len(sys.argv)==4: sys.exit(0 if bracket(int(sys.argv[1]),sys.argv[2],sys.argv[3]) else 1)
    if len(sys.argv)!=1: sys.exit('usage: exact.py | exact.py BETA LOW HIGH')
    ok=bracket(2,'0.662924181547570518','0.662924181547570519') and bracket(3,'0.749773456616801427','0.749773456616801428')
    if not ok: sys.exit(1)
    getcontext().prec=130
    for b,dl in ((2,(4,8,12,16,20)),(3,(4,8,12,16,20))): g=threshold(b); crossing(b,g,dl); remark(b,g,(5,10,20,40,70))
    print('exact.py: all assertions passed')
