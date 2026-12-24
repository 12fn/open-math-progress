"""Theorem Q: a long cycle, one forward and one backward bunch of ants. The ORIGINAL model p'=delta(p+forward+backward), edge list, 120 digits.
growth: nothing is lost, inflow A^t, A^2(A-1)<1-delta. loss: inflow 1, survival m at v and on the cycle, K on the second path
(two vertices, sqrt(K) each), 1-m<eps K/(1+K), K<m. Two controls beyond the condition: there the best path must overtake the cycle."""
import sys
if not __debug__: sys.exit("run without -O")
from mpmath import mp, mpf, sqrt, log, ceil
mp.dps=120
def run(dl,A,m0,K0,n,y0,periods):
    X=['x%d'%i for i in range(1,n)];C=['v']+X+['v'];E=[('s','v'),('v','d'),('s','w1'),('w1','w2'),('w2','d')]+list(zip(C,C[1:]))
    sv={x:m0 for x in ['v']+X};sv['w1']=sv['w2']=sqrt(K0)
    O={};I={}
    for a in E:O.setdefault(a[0],[]).append(a);I.setdefault(a[1],[]).append(a)
    m=m0/A;K=K0/A**2;e=1-dl/A;u=(1-e)/e
    p={a:u*e/m for a in E};p['s','v']=p['v','d']=u*y0;p['s','w1']=p['w2','d']=p['w1','w2']=u*(1+K)
    F={x:mpf(0) for x in sv};B=dict(F);F['v']=B['v']=mpf(1);w=sqrt(K0)/A;F['w1']=B['w2']=w;F['w2']=B['w1']=w*w;At=mpf(1);out=[]
    for t in range(n*periods+1):
        if t%n==0:
            cy=min(p['v','x1'],p[X[-1],'v'])
            out.append((p['s','v']/(p['s','v']+p['s','w1']),max(p['s','v'],p['v','d'])/cy,F['v']/((m*A)**t),max(F[x] for x in X)/F['v']))
        F['s']=At;B['d']=At;G={x:mpf(0) for x in list(sv)+['d']};H={x:mpf(0) for x in list(sv)+['s']};q={}
        fo={x:F[x]/sum(p[a] for a in O[x]) for x in O};bi={x:B[x]/sum(p[a] for a in I[x]) for x in I}
        for a in E:
            f=fo[a[0]]*p[a];b=bi[a[1]]*p[a];G[a[1]]+=f;H[a[0]]+=b;q[a]=dl*(p[a]+f+b)
        p=q;F={x:sv[x]*G[x] for x in sv};B={x:sv[x]*H[x] for x in sv};At*=A
    return out
S=lambda x:mp.nstr(x,3)
def case(name,dl,A,m0,K0,y0=None,n=None,per=40):
    dl,A,m0,K0=[mpf(str(x)) for x in (dl,A,m0,K0)];m=m0/A;K=K0/A**2;e=1-dl/A;u=1-e*K/(1+K);ok=u<m
    if n is None:
        n=2
        while (1+u/m)*(u/m)**(n-1)>=mpf('.5'):n+=1        # one period then multiplies P*/cycle by less than about 1/2
    y0=((1-e)/m)**(2*n)/mpf(10)**20     # must be small against the decay (1-eps)^n of the cycle edges between two visits
    o=run(dl,A,m0,K0,n,y0,per);print(name,"delta %s A %s m %s K %s u/m %s n %d | P* share at s: %s -> %s | P*/cycle: %s -> %s | bunch %s stray %s"%(S(dl),S(A),S(m0),S(K0),S(u/m),n,S(o[0][0]),S(o[-1][0]),S(o[0][1]),S(o[-1][1]),S(o[-1][2]),S(o[-1][3])),flush=True)
    return ok,o,n
def falls(o): return o[-1][0]<o[0][0]*1e-6 and o[-1][1]<o[0][1]*mpf('.6')**38 and abs(o[-1][2]-1)<1e-9 and all(b[1]<a[1] for a,b in zip(o,o[1:]))
for dl,A,N in ((.05,1.44,114),(.1,1.4,36),(.5,1.1,8),(.5,1.25,33),(.8,1.1,39),(.9,1.07,150)):
    assert A*A*(A-1)<1-dl;ok,o,n=case("growth",dl,A,1,1);assert ok and falls(o) and n==N
for dl,m,K,N in ((.1,.72,.715,11),(.5,.82,.81,26),(.9,.96,.95,153)):
    assert 1-m<(1-dl)*K/(1+K) and K<m;ok,o,n=case("loss",dl,1,m,K);assert ok and falls(o) and n==N
print("controls beyond the condition, same start:")
for dl,A,n in ((.5,1.35,40),(.9,1.1,80)):
    ok,o,_=case("growth",dl,A,1,1,n=n,per=100);assert not ok and o[-1][1]>max(1,100*o[0][1])
print("ALL OK")
