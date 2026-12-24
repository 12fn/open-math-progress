"""Theorem L (proof-lossy-cycle.md): constant inflow, every directed cycle loses ants, and the best path still dies out.
Graph s->v->d, s->w->d, v->x->v, inflow 1 at s and at d, survival m at v and x, K at w, scaled scent (0.1), eps=1-delta.
1. the numerical inequalities of the proof, in exact fractions on a grid of eps and omega, at the worst allowed m and K;
2. the full model with 60 digits: at every step the four invariants (i)-(iv) of the proof are asserted, for eps=0.2, 0.5, 0.9;
3. the same with random starts, random omega and random M allowed by the theorem;
4. controls: the same start with the ants split evenly between v and x, and the same losses with slower evaporation, must recover.
Parts 2 to 4 are high precision runs, not proofs. usage: check_lossy.py [SEED]"""
import random, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
if not __debug__: sys.exit("refuses to run under -O")
getcontext().prec=60; TOL=D(10)**-40
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def constants(eps,om,N):
    """eta, y0, q, smallest allowed m, smallest allowed K (N = Fraction or Decimal)"""
    q=eps**2*om**2; return eps*om**2/N(400), eps**3*om**4/N(220000), q, 1-q/N(12), 1-q/N(10)
# 1. exact inequalities
grid=0
for i in range(1,100):
    for j in range(1,51):
        eps,om=Fr(i,100),Fr(j,50); eta,y0,q,m,K=constants(eps,om,Fr); h=1/(1+K); E,O=(1+om)/2,(1-om)/2
        P=lambda e: 1-eps+eps*h/(1-eta)+eps*(e+eta)/(1-2*eta)
        assert P(E)*P(O)<=m*m*(1-q/100)
        assert max(P(E),P(O))<=Fr(1677,1000)*m
        assert Fr(101,100)*(1+Fr(1677,1000))*y0*100/q<=eta/2
        assert (1+eta)/(1-2*eta)<=Fr(101,100) and h/(1-eta)<=Fr(54,100)
        assert Fr(1677,1000)*300/q*y0<=eta and (1+K)*(1-eta)>1
        grid+=1
print("proof constants: %d pairs (eps, omega), all inequalities hold in exact fractions"%grid)
# the model
def step(s,eps,m,K):
    y,z,a,c,j,r,Fv,Bv,Fx,Bx,Fw,Bw=s   # sv, vd, vx, xv, sw, wd, then forward and backward ants at v, x, w
    ps=1/(y+j); bd=1/(z+r); pv=Fv/(a+z); bv=Bv/(c+y); k=1-eps
    return (k*y+eps*y*(ps+bv), k*z+eps*z*(pv+bd), k*a+eps*(a*pv+Bx), k*c+eps*(Fx+c*bv), k*j+eps*(j*ps+Bw), k*r+eps*(r*bd+Fw),
            m*(y*ps+Fx), m*(z*bd+Bx), m*a*pv, m*c*bv, K*j*ps, K*r*bd)
def shares(s): y,z,a,c,j,r=s[:6]; return y/(y+j), z/(z+r), z/(z+a), y/(y+c)
def follow(s,eps,om,m,K,M,T):
    """the invariants of the proof at every step 0..T"""
    eta,y0,q,m0,K0=constants(eps,om,D); assert m0<=m<1 and K0<=K<m and 0<M<=300/q
    E=[(1+om)/2,(1-om)/2]; size=M; half=y0
    for t in range(T+1):
        y,z,a,c,j,r,Fv,Bv,Fx,Bx,Fw,Bw=s; p=t%2
        assert all(abs(u/size-E[p])<=eta+TOL for u in (Fv,Bv)) and all(abs(u/size-E[1-p])<=eta+TOL for u in (Fx,Bx)),("(i)",t)
        assert min(a,c)/size>=1-2*eta-TOL,("(ii)",t)
        assert min(j,r)>=(1+K)*(1-eta)-TOL and min(Fw,Bw)>=K*(1-eta)-TOL,("(iii)",t)
        assert max(y,z)/size<=half*(D('1.677') if p else 1)*(1+TOL),("(iv)",t)
        s=step(s,eps,m,K); size*=m
        if p: half*=1-q/100
    return s
sc=lambda x:"%.1e"%x
# 2. omega=1, M=1, the simplest example: all ants of the loop are at v at time 0
def example(eps,om=D(1)):
    eta,y0,q,m,K=constants(eps,D(1),D); E,O=(1+om)/2,(1-om)/2
    return (y0,y0,D(1),D(1),1+K,1+K,E,E,O,O,K,K),m,K
for e in ('.2','.5','.9'):
    eps=D(e); s,m,K=example(eps); first=max(shares(s)); T={'.2':40000,'.5':10000,'.9':5000}[e]; s=follow(s,eps,D(1),m,K,D(1),T); last=max(shares(s))
    assert last<first*D(10)**-8 and abs(s[10]-K)<D(10)**-8 and abs(s[4]-1-K)<D(10)**-8,("does not die out",e,last)
    print("delta %.1f, loss %.2f%% at v and x, %.2f%% at w: largest share of the best path %s at the start, %s at step %d"%(1-eps,100*(1-m),100*(1-K),sc(first),sc(last),T))
# 3. random allowed starts
runs=0
for _ in range(60):
    eps=D(random.randint(2,98))/100; om=D(random.choice((-1,1))*random.randint(20,100))/100; eta,y0,q,m0,K0=constants(eps,om,D)
    U=lambda lo,hi: lo+(hi-lo)*D(random.random())
    K=U(K0,D(1)-q/12); m=U(max(m0,K),D(1)); M=300/q*D(10)**D(-random.uniform(0,6)); E,O=(1+om)/2,(1-om)/2
    if not K<m<1: continue
    w=lambda c: max(D(0),U(c-eta/2,c+eta/2))*M
    s=(y0*M*U(D('.01'),1),y0*M*U(D('.01'),1),M*U(1-2*eta,D(3)),M*U(1-2*eta,D(3)),(1+K)*(1-eta)*U(D(1),D(5)),(1+K)*(1-eta)*U(D(1),D(5)),w(E),w(E),w(O),w(O),K*(1-eta)*U(D(1),D(5)),K*(1-eta)*U(D(1),D(5)))
    follow(s,eps,om,m,K,M,1500); runs+=1
assert runs>=55
print("%d random starts allowed by the theorem, 1500 steps each: every invariant holds at every step"%runs)
# 4. controls that must recover
def recovers(s,eps,m,K,cap):
    for t in range(cap):
        if t%500==0 and min(shares(s))>D('.99'): return t
        s=step(s,eps,m,K)
    raise AssertionError("control does not recover: "+str([sc(x) for x in shares(s)]))
for e in ('.2','.5','.9'):
    eps=D(e); s,m,K=example(eps,D(0)); t=recovers(s,eps,m,K,1000000)
    print("control, delta %.1f, same but half of the ants at v and half at x: all shares above 0.99 at step %d"%(1-eps,t))
s,m,K=example(D('.5')); t=recovers(s,D('.05'),m,K,1000000)
print("control, the losses and the start of the example for delta 0.5, but delta 0.95: all shares above 0.99 at step %d"%t)
print("ALL OK")
