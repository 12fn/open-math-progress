import random, math, json, sys, time
from collections import Counter, defaultdict
from count import count
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
out=defaultdict(Counter); fails=[]
def rot(a,th): return [x*math.cos(th) for x in a],[x*math.sin(th) for x in a]
def rand_line(n):
    while True:
        a=sorted(rng.uniform(-3,3) for _ in range(n))
        if rng.random()<0.2: a[rng.randrange(n)]=0.0   # a site at the origin
        a=sorted(a)
        if min(a[i+1]-a[i] for i in range(n-1))>0.05: break
    m=[math.exp(rng.uniform(-3,2)) for _ in range(n)]
    if rng.random()<0.15: a=[abs(x)+0.1*(i+1) for i,x in enumerate(a)]  # one-signed
    return a,m
def G_pair(a,m):
    """independent: does strictly convex G have a stationary point with s>x^2? (Newton/descent on G)"""
    # minimise G(x,s)=s/2+sum m/sqrt(s-2ax+a^2) on domain; use scipy-free damped Newton
    import itertools
    def G(x,s):
        v=s/2
        for ai,mi in zip(a,m):
            L=s-2*ai*x+ai*ai
            if L<=0: return math.inf
            v+=mi/math.sqrt(L)
        return v
    x,s=0.0, max(ai*ai for ai in a)+1
    for _ in range(500):
        gx=gs=hxx=hxs=hss=0.0
        for ai,mi in zip(a,m):
            L=s-2*ai*x+ai*ai
            gx+= mi*ai*L**-1.5; gs+= -0.5*mi*L**-1.5
            c=0.75*mi*L**-2.5
            hxx+=c*4*ai*ai; hxs+=c*(-2*ai); hss+=c
        gs+=0.5
        det=hxx*hss-hxs*hxs
        dx=-( hss*gx-hxs*gs)/det; ds=-(-hxs*gx+hxx*gs)/det
        t=1.0; g0=G(x,s)
        while G(x+t*dx,s+t*ds)>g0+1e-4*t*(gx*dx+gs*ds) and t>1e-12: t/=2
        x+=t*dx; s+=t*ds
        if abs(t*dx)+abs(t*ds)<1e-14: break
    if abs(gx)+abs(gs)>1e-6: return None  # no minimiser (one-signed sites)
    return s-x*x
t0=time.time()
for n in range(2,7):
    for trial in range(60 if n<5 else 40):
        a,m=rand_line(n); th=rng.uniform(0,2*math.pi); cx,cy=rot(a,th)
        k,info=count(cx,cy,m)
        out[('line',n)][k]+=1
        try: gp=G_pair(a,m)
        except (ZeroDivisionError,OverflowError,ValueError): gp=None
        pred = n+3 if (gp is not None and gp>1e-9) else n+1
        if k is None or k!=pred: fails.append(('line',n,a,m,th,k,info if k is None else None,gp))
        for eps in (1e-2,1e-4):
            for _ in range(3):
                qx=[x+rng.gauss(0,eps) for x in cx]; qy=[y+rng.gauss(0,eps) for y in cy]
                qm=[x*(1+rng.gauss(0,eps)) for x in m]
                k2,inf2=count(qx,qy,qm)
                out[('pert',n,eps)][k2]+=1
                if k2 is None or k2>n+3: fails.append(('pert',n,eps,qx,qy,qm,k2,inf2 if k2 is None else None))
    # sharp family and degenerate family
    a=[i-(n+1)/2 for i in range(1,n+1)]
    ms=[(x*x+1)**1.5/n for x in a]
    k,_=count(a,[0.0]*n,ms); out[('sharp',n)][k]+=1
    for _ in range(10):
        eps=1e-3
        qy=[rng.gauss(0,eps) for _ in a]; qx=[x+rng.gauss(0,eps) for x in a]; qm=[x*(1+rng.gauss(0,eps)) for x in ms]
        k2,_=count(qx,qy,qm); out[('sharp-pert',n)][k2]+=1
    # triple zero: b not a site, m_i = w_i |b-a_i|^3 with w uniform (sum a_i w_i=0)
    b=0.37 if n%2==0 else 0.5*(a[n//2]+a[n//2+1])*0.9+0.03
    md=[abs(b-x)**3/n for x in a]
    k,info=count(a,[0.0]*n,md,minw=1e-12)
    out[('triple-base',n)][k]+=1
    for _ in range(15):
        eps=rng.choice([1e-3,1e-4])
        qx=[x+rng.gauss(0,eps) for x in a]; qy=[rng.gauss(0,eps) for _ in a]; qm=[x*(1+rng.gauss(0,eps)) for x in md]
        k2,inf2=count(qx,qy,qm,minw=1e-13)
        out[('triple-pert',n)][k2]+=1
        if k2 is not None and k2>n+3: fails.append(('triple-pert',n,qx,qy,qm,k2))
    # far-from-line random planar configs (informational)
    for _ in range(15):
        cx=[rng.uniform(-3,3) for _ in range(n)]; cy=[rng.uniform(-3,3) for _ in range(n)]
        m=[math.exp(rng.uniform(-3,2)) for _ in range(n)]
        k2,_=count(cx,cy,m); out[('planar-random',n)][k2]+=1
    print(n, {str(k):dict(v) for k,v in out.items() if k[1]==n}, round(time.time()-t0), flush=True)
print('FAILS',len(fails))
for f in fails[:30]: print(f)
