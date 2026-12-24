"""Theorem N (proof-multiplicative.md): inflows f*A^t and b*A^t, no loss anywhere, and the shortest path still dies out.
Graph s->v->d, v->x->v and a path s->w1->...->d with L>=3 edges. For L=3 it is the network drawn in README.md (v=u, w1=a, w2=b).
1. the numerical inequalities of the proof, in exact fractions, at the smallest allowed m=1/A;
2. the ORIGINAL model (no rescaling, no loss, growing inflow) with 60 digits, on an edge list: at every step the invariants (i)-(iv)
   of the proof are asserted, written in original units. First the simplest example for delta=0.1, 0.5, 0.8, then random allowed starts;
3. controls that must recover: the same start with the ants split evenly between v and x, and the growth factor A=1.1 at delta=0.9.
Parts 2 and 3 are high precision runs, not proofs. usage: check_mult.py [SEED]"""
import random, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
if not __debug__: sys.exit("refuses to run under -O")
getcontext().prec=60; TOL=D(10)**-40
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
loss=lambda q,L: q/(4*L)                      # largest 1-1/A allowed by the theorem
# 1. exact inequalities; r is the share of the inflow at the terminal next to the edge
grid=0
for i in range(1,40):
  for ri in range(1,20):
    for gi in (1,4,7,10):
      for L in (3,4,5,9):
        eps,r=Fr(i,40),Fr(ri,20); sg=min(r,1-r)*Fr(gi,10); q=(eps*sg)**2; m=1-loss(q,L); K=m**(L-1); eta=eps*sg**2/100; y0=eps**3*sg**4/1100
        h=r/(r+K*(1-r)); f=[1-eps+eps*h/(1-eta)+eps*(1-r+s+eta)/(1-2*eta) for s in (sg,-sg)]
        assert f[0]*f[1]<=m*m*(1-q/2)
        assert max(f)<=Fr(16,10)*m
        assert Fr(101,100)*Fr(26,10)*2*y0/q<=eta/2 and (1+eta)/(1-2*eta)<=Fr(101,100) and 1/(1-eta)<=Fr(101,100)
        assert Fr(96,10)*y0/q<=eta*(r+K*(1-r))*(1-eta)
        grid+=1
print("proof constants: %d cases (1-delta/A, f:b, sigma, L), all inequalities hold in exact fractions"%grid)
# the original model
class Net:
    def __init__(s,L):
        s.L=L; W=['s']+['w%d'%i for i in range(1,L)]+['d']; s.long=list(zip(W,W[1:]))
        s.E=[('s','v'),('v','d'),('v','x'),('x','v')]+s.long; s.V=['v','x']+W[1:-1]
        s.out={u:[e for e in s.E if e[0]==u] for u in s.V+['s']}; s.inn={u:[e for e in s.E if e[1]==u] for u in s.V+['d']}
    def step(s,p,F,B,delta):
        fl=dict.fromkeys(s.E,D(0)); G=dict.fromkeys(s.V+['s','d'],D(0)); H=dict(G)
        for u,es in s.out.items():
            k=F[u]/sum(p[e] for e in es)
            for e in es: w=k*p[e]; fl[e]+=w; G[e[1]]+=w
        for u,es in s.inn.items():
            k=B[u]/sum(p[e] for e in es)
            for e in es: w=k*p[e]; fl[e]+=w; H[e[0]]+=w
        return {e:delta*(p[e]+fl[e]) for e in s.E},G,H
    def shares(s,p):
        a,z=p['s','v'],p['v','d']
        return a/(a+p['s','w1']), z/(z+p[s.long[-1]]), z/(z+p['v','x']), a/(a+p['x','v'])
def start(N,delta,A,f,b,sg,M,r=None,even=False):
    """a start allowed by the theorem, in original units; r() in [0,1] varies it, without r it is the simplest one"""
    L=N.L; m=1/A; eps=1-delta/A; S=f+b; rho=f/S; q=(eps*sg)**2; K=m**(L-1); eta=eps*sg**2/100; y0=eps**3*sg**4/1100
    c=(lambda lo,hi: lo+(hi-lo)*D(r())) if r else None; u=S*(1-eps)/eps; top=y0*min(M,6/q)
    up=lambda x: x*(1-eta)*c(D(1),D(4)) if r else x
    p={e:u*(up(D(1)) if r else D(1)) for e in N.E}
    for e in (('s','v'),('v','d')): p[e]=u*top*(c(D('.01'),D(1)) if r else 1)
    for e in (('v','x'),('x','v')): p[e]=u*M*(c(1-2*eta,D(3)) if r else 1)
    p[N.long[0]]=u*up(rho+K*(1-rho)); p[N.long[-1]]=u*up(1-rho+K*rho)
    g=lambda x: S*M*(max(D(0),c(x-eta/2,x+eta/2)) if r else x); s=0 if even else sg
    F={'v':g(rho+s),'x':g(rho-s)}; B={'v':g(1-rho+s),'x':g(1-rho-s)}
    for i in range(1,L): F['w%d'%i]=up(f*m**i); B['w%d'%i]=up(b*m**(L-i))
    return p,F,B
def follow(N,st,delta,A,f,b,sg,M,T):
    L=N.L; m=1/A; eps=1-delta/A; S=f+b; rho=f/S; q=(eps*sg)**2; K=m**(L-1); eta=eps*sg**2/100
    assert A>1 and 0<abs(sg)<=min(rho,1-rho) and 1-m<=loss(q,L)
    p,F,B=st; u=S*(1-eps)/eps; At=D(1); cap=max(p['s','v'],p['v','d'])
    for t in range(T+1):
        s=sg if t%2==0 else -sg; k=1-eta-TOL
        assert all(abs(x/(S*M)-y)<=eta+TOL for x,y in ((F['v'],rho+s),(F['x'],rho-s),(B['v'],1-rho+s),(B['x'],1-rho-s))),("(i)",t)
        assert min(p['v','x'],p['x','v'])>=u*M*(1-2*eta-TOL),("(ii)",t)
        assert p[N.long[0]]>=At*u*(rho+K*(1-rho))*k and p[N.long[-1]]>=At*u*(1-rho+K*rho)*k,("(iii)",t)
        assert all(F['w%d'%i]>=At*f*m**i*k and B['w%d'%i]>=At*b*m**(L-i)*k for i in range(1,L)),("(iii)",t)
        assert max(p['s','v'],p['v','d'])<=cap*(D('1.6') if t%2 else 1)*(1+TOL),("(iv), in original units",t)
        F['s']=f*At; B['d']=b*At; p,F,B=N.step(p,F,B,delta); At*=A
        if t%2: cap*=1-q/2
    return p
sc=lambda x:"%.1e"%x
one,half=D(1),D('.5'); H=Net(3)
A0=lambda delta: 1+(1-delta)**2/48            # f=b, L=3, sigma=1/2
for d,T in (('.1',3000),('.5',6000),('.8',30000)):
    dl=D(d); A=A0(dl); st=start(H,dl,A,one,one,half,half); a,b0=max(H.shares(st[0])),max(st[0]['s','v'],st[0]['v','d']); p=follow(H,st,dl,A,one,one,half,half,T)
    z=max(H.shares(p)); assert z<a*D(10)**-20
    print("delta %s, A=%.6f: largest share of the shortest path %s at the start, %s at step %d; its scent in original units %s -> %s"%(dl,A,sc(a),sc(z),T,sc(b0),sc(max(p['s','v'],p['v','d']))))
for _ in range(40):
    N=Net(random.randint(3,7)); dl=D(random.randint(2,97))/100; f,b=(D(random.randint(1,30))/10 for _ in "fb"); rho=f/(f+b)
    sg=min(rho,1-rho)*D(random.choice((1,random.uniform(.3,1))))*random.choice((1,-1)); A=1+((1-dl)*sg)**2/(4*N.L)*D(random.choice((1,random.uniform(.05,1)))); M=D(10)**D(random.uniform(-2,3))
    follow(N,start(N,dl,A,f,b,sg,M,random.random),dl,A,f,b,sg,M,400)
print("40 random allowed starts, L from 3 to 7, unequal inflows, 400 steps each: every invariant holds at every step")
def recovers(dl,A,even,cap):
    p,F,B=start(H,dl,A,one,one,half,half,even=even); At=D(1)
    for t in range(cap):
        if t%100==0 and min(H.shares(p))>D('.99'): return t
        F['s']=B['d']=At; p,F,B=H.step(p,F,B,dl); At*=A
    raise AssertionError("control does not recover: "+str([sc(x) for x in H.shares(p)]))
for d in ('.1','.5','.8'): dl=D(d); print("control, delta %s, same but half of the ants at v and half at x: all shares above 0.99 at step %d"%(dl,recovers(dl,A0(dl),True,700000)))
print("control, delta 0.9, A=1.1 (growth far outside the theorem), unequal groups: all shares above 0.99 at step %d"%recovers(D('.9'),D('1.1'),False,300000))
print("ALL OK")
