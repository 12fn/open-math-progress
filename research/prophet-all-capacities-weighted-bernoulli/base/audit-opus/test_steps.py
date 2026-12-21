import random, math, itertools
from multiprocessing import Pool
from search_lb import V_of, P_of, RHO
C=1/RHO
def pmf(ps):
    pm=[1.0,0,0,0]
    for q in ps: pm=[pm[0]*(1-q), pm[1]*(1-q)+pm[0]*q, pm[2]*(1-q)+pm[1]*q, pm[3]+pm[2]*q]
    return pm
def d3(pm): return 3*pm[0]+2*pm[1]+pm[2]
def T(xs,ys):
    px=pmf(xs); pxy=pmf(xs+ys); r=1.0
    for q in ys: r*=1-q
    z,v=px[0],px[1]
    return z*(2*C-d3(px))+v*r*(C-d3(pxy))
# Test A: inequality (7) over arbitrary Bernoulli sums
def testA(seed):
    rnd=random.Random(seed); K=3*C-4; best=-9
    for rep in range(40):
        nx,ny=rnd.randint(0,12),rnd.randint(0,12)
        xs=[rnd.random()**rnd.choice([1,3]) for _ in range(nx)]; ys=[rnd.random()**rnd.choice([1,3]) for _ in range(ny)]
        cur=T(xs,ys); s=0.5
        for it in range(3000):
            nxs=[min(max(q+rnd.gauss(0,s*0.2),0),1) for q in xs]; nys=[min(max(q+rnd.gauss(0,s*0.2),0),1) for q in ys]
            t=T(nxs,nys)
            if t>cur: cur,xs,ys=t,nxs,nys
            else: s=max(s*0.999,0.01)
        best=max(best,cur-K)
    return best
# Test A2: Poisson limit of (7): many tiny trials
def poisA():
    K=3*C-4; best=-9
    for i in range(301):
        for j in range(301):
            x=i/50; y=j/50; l=x+y
            z=math.exp(-x); v=x*z; r=math.exp(-y)
            D=lambda t: math.exp(-t)*(3+2*t+t*t/2)
            best=max(best, z*(2*C-D(x))+v*r*(C-D(l))-K)
    return best
# Test C: sorting claim on small weighted Bernoulli lists
def testC(seed):
    rnd=random.Random(seed); viol=0
    for _ in range(400):
        n=rnd.randint(2,6)
        offs=[(math.exp(rnd.uniform(-2,2)),rnd.random()) for _ in range(n)]
        vals=[V_of([[o] for o in perm]) for perm in itertools.permutations(offs)]
        vs=V_of([[o] for o in sorted(offs)])
        if vs>min(vals)+1e-12: viol+=1
    return viol
# Test B: 4-level instances with arbitrary per-offer probabilities (jackpot block arbitrary)
def testB(seed):
    rnd=random.Random(seed)
    def build(par):
        jp,xp,yp,(A,B,Jw)=par
        return [[(B,1.0)]]*3+[[(A,q)] for q in yp]+[[(1.0,q)] for q in xp]+[[(Jw,q)] for q in jp]
    def rat(par):
        jp,xp,yp,(A,B,Jw)=par
        if not (0<B<=A<=1<=Jw): return 9
        return V_of(build(par))/P_of(build(par))
    best=9
    for rep in range(6):
        par=([rnd.random()*0.5 for _ in range(rnd.randint(1,6))],[rnd.random()*0.3 for _ in range(rnd.randint(1,30))],
             [rnd.random()*0.3 for _ in range(rnd.randint(1,30))],(0.7,0.55,rnd.uniform(1,50)))
        cur=rat(par); s=0.3
        for it in range(1500):
            jp,xp,yp,(A,B,Jw)=par
            f=lambda L:[min(max(q+rnd.gauss(0,0.05*s),0),1) for q in L]
            npar=(f(jp),f(xp),f(yp),(A+rnd.gauss(0,0.03*s),B+rnd.gauss(0,0.03*s),Jw*math.exp(rnd.gauss(0,0.2*s))))
            r=rat(npar)
            if r<cur: cur,par=r,npar
            else: s=max(s*0.998,0.02)
        best=min(best,cur)
    return best
if __name__=='__main__':
    print('A2 Poisson-limit max of T-(3c-4) on grid:',poisA())
    with Pool(4) as p:
        a=p.map(testA,range(8)); print('A: max T_c-(3c-4) over Bernoulli sums:',max(a))
        c=p.map(testC,range(4)); print('C: sorting violations:',sum(c),'of',1600)
        b=p.map(testB,range(8)); print('B: min ratio 4-level arbitrary-prob:',min(b),'rho',RHO,'below?',min(b)<RHO)
