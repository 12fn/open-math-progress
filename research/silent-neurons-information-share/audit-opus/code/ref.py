# independent referee check: everything from the joint table p(s,r); 60-digit floats with explicit margins, no reduced form
import random, sys
from mpmath import mp, mpf, log, quad, exp, sqrt, pi, inf
if not __debug__: sys.exit("no -O")
mp.dps=60
def info(rho,Q0,Q1):
    # H(r)-H(r|s) route for total, and pointwise joint sums for the two rows
    J1=[rho*a for a in Q1]; J0=[(1-rho)*b for b in Q0]; P=[a+b for a,b in zip(J1,J0)]
    S=sum(j*log(j/(p*(1-rho))) for j,p in zip(J0,P) if j>0)
    T=sum(j*log(j/(p*rho)) for j,p in zip(J1,P) if j>0)
    hx=lambda v:-sum(t*log(t) for t in v if t>0)
    tot=hx([rho,1-rho])-sum(p*hx([a/p,b/p]) for a,b,p in zip(J1,J0,P) if p>0)
    assert abs(tot-S-T)<mpf(10)**-50 and tot<=hx([rho,1-rho])+mpf(10)**-50
    return S,T
c=lambda r:1+r/log(1-r); C=lambda r:(1-r)/-log(r)
rng=random.Random(777)
def rrho():
    k=rng.random()
    if k<.33: return mpf(10)**(-mpf(rng.uniform(.3,4)))
    if k<.66: return 1-mpf(10)**(-mpf(rng.uniform(.3,4)))
    return mpf(rng.uniform(1e-4,1-1e-4))
def pr(n):
    w=[mpf(10)**(-rng.uniform(0,rng.choice([.5,3,12]))) if rng.random()<.8 else mpf(0) for _ in range(n)]
    s=sum(w); return [x/s for x in w] if s>0 else pr(n)
gl=gu=mpf(9); n=0
for _ in range(30000):
    r=rrho(); m=rng.randint(2,12); Q0,Q1=pr(m),pr(m)
    if rng.random()<.2: # tiny perturbation
        e=mpf(10)**-rng.randint(1,8); Q1=[(1-e)*a+e*b for a,b in zip(Q0,Q1)]
    if max(abs(a-b) for a,b in zip(Q0,Q1))<mpf(10)**-14: continue
    S,T=info(r,Q0,Q1); s=S/(S+T); n+=1
    assert r/2<c(r)<s<C(r),(r,Q0,Q1)
    gl=min(gl,(s-c(r))/c(r)); gu=min(gu,(C(r)-s)/C(r))
print("random ok",n,"closest relative gap lower/upper",mp.nstr(gl,5),mp.nstr(gu,5))
for r in map(mpf,["0.0001","0.01","0.3","0.5","0.97","0.9999"]):
    L=-log(1-r)
    for k in (2,6,12):
        d=mpf(10)**-k; S,T=info(r,[d,1-d],[mpf(0),mpf(1)]); s=S/(S+T); assert c(r)<s<=c(r)+r*d/L<c(r)+d
        S2,T2=info(r,[mpf(0),mpf(1)],[d,1-d]); u=S2/(S2+T2); assert C(r)-d<u<C(r)
    e=(1-r)*d; assert abs((s-c(r))/(e*r*(r-c(r))/(2*(1-r)*L))-1)<1e-5
    # mutually singular
    S,T=info(r,[mpf(1),0],[0,mpf(1)]); H=-r*log(r)-(1-r)*log(1-r); assert abs(S+T-H)<1e-50 and c(r)<S/(S+T)<C(r)
print("families, singular pairs, second-order term ok")
# continuous + atom: Q0=N(0,1); Q1=1/2 N(1,1)+1/2 atom at 0
g=lambda x,m:exp(-(x-m)**2/2)/sqrt(2*pi)
mp.dps=25
for r in map(mpf,["0.001","0.1","0.5","0.95"]):
    p=lambda x:r*g(x,1)/2+(1-r)*g(x,0); pts=[-12,-4,-1,0,1,2,4,8,14]
    S=(1-r)*quad(lambda x:g(x,0)*log(g(x,0)/p(x)),pts); T=r*(quad(lambda x:g(x,1)/2*log(g(x,1)/2/p(x)),pts)+mpf(1)/2*log(1/r))
    s=S/(S+T); assert c(r)<s<C(r); print("mixed law rho",r,mp.nstr(s,8))
print("rho      rho/2 %     c %          C %")
for x in ["0.01","0.05","0.1","0.2","0.5","0.9"]:
    r=mpf(x); print(x,mp.nstr(50*r,5),mp.nstr(100*c(r),9),mp.nstr(100*C(r),9),"%.2f %.2f"%(100*c(r),100*C(r)))
# extension: share vs r(m), r(M)
mp.dps=60
def rr(f,r):
    a=(1-f)*log((1-f)/(1-r)) if f<1 else mpf(0); b=f*log(f/r) if f>0 else mpf(0)
    return (a+f-r)/(a+b)
for _ in range(1500):
    r=rrho(); fs=sorted(set([mpf(rng.random())**rng.choice([1,4]) for _ in range(40)]+[mpf(0),mpf(1)])); fs=[f for f in fs if abs(f-r)>1e-9]
    v=[rr(f,r) for f in fs]; assert all(p<q for p,q in zip(v,v[1:])); assert all((x<r)==(f<r) for x,f in zip(v,fs))
    assert abs(v[0]-c(r))<1e-40 and abs(v[-1]-C(r))<1e-40
cnt=0
while cnt<8000:
    k=rng.randint(2,8); P=pr(k); a,b=sorted([rng.random(),rng.random()]); f=[mpf(rng.uniform(a,b)) for _ in P]
    r=sum(p*x for p,x in zip(P,f)); sup=[x for p,x in zip(P,f) if p>0]
    if max(sup)-min(sup)<1e-6: continue
    S,T=info(r,[p*(1-x)/(1-r) for p,x in zip(P,f)],[p*x/r for p,x in zip(P,f)]); s=S/(S+T)
    assert rr(min(sup),r)<s<rr(max(sup),r); cnt+=1
r,m,M=mpf("0.2"),mpf("0.1"),mpf("0.4")
for f1,f2,t in ((m,r+mpf(10)**-9,rr(m,r)),(r-mpf(10)**-9,M,rr(M,r))):
    w=(f2-r)/(f2-f1); S,T=info(r,[w*(1-f1)/(1-r),(1-w)*(1-f2)/(1-r)],[w*f1/r,(1-w)*f2/r]); print("ext sharp",mp.nstr(S/(S+T),10),mp.nstr(t,10)); assert abs(S/(S+T)-t)<1e-6
print("extension ok")
