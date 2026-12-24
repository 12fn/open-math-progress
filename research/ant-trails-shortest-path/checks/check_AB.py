"""Theorems A and B, tested on the raw one-step map with a finite-difference Jacobian. Random digraphs, cycles allowed.
Leakage at vertices. State = (p, F, B). No formula from the proof enters the map.
The delay in the root formula does not move the threshold 1, so an error there would not be seen here.
usage: check_AB.py seed runs"""
import sys, numpy as np, networkx as nx
if not __debug__: sys.exit("do not run with -O")
rng=np.random.default_rng(int(sys.argv[1])); runs=int(sys.argv[2])
st=dict(steady=0,stable=0,unstable=0,cyc=0)
r=0
while r<runs:
    n=int(rng.integers(3,8)); G=nx.DiGraph(); V=list(range(n)); d=n-1
    for u in V[:-1]:
        for v in V[1:]:
            if u!=v and rng.random()<(.55 if u<v else .25): G.add_edge(u,v)
    if not (G.has_node(0) and G.has_node(d) and nx.has_path(G,0,d)): continue
    r+=1
    # keep only vertices on some walk s->d plus dead ends reachable; m in (.3,.99)
    m=np.ones(n); m[1:-1]=rng.uniform(.3,.99,n-2); f,b=10**rng.uniform(-1,1,2); dl=float(rng.uniform(.02,.98)); 
    E=list(G.edges); eu=np.array([e[0] for e in E]); ev=np.array([e[1] for e in E]); ne=len(E)
    def step(z):                                     # paper's rule, unscaled
        p,F,B=z[:ne],z[ne:ne+n].copy(),z[ne+n:].copy(); F[0]=f; B[d]=b
        o=np.bincount(eu,p,n); i=np.bincount(ev,p,n)
        fe=np.where(p>0,F[eu]*p/np.where(o[eu]>0,o[eu],1),0); be=np.where(p>0,B[ev]*p/np.where(i[ev]>0,i[ev],1),0)
        F2=m*np.bincount(ev,fe,n); B2=m*np.bincount(eu,be,n); F2[[0,d]]=0;B2[[0,d]]=0
        return np.concatenate([dl*(p+fe+be),F2,B2])
    paths=list(nx.all_simple_paths(G,0,d)); mu=np.array([np.prod(m[q]) for q in paths]); best=mu.argmax()
    j=int(rng.integers(len(paths))) if rng.random()<.6 else best
    q=paths[j]; M=mu[j]; K=(1-dl)/dl
    z=np.zeros(ne+2*n); s=1.
    for x,y in zip(q[:-1],q[1:]):
        s*=m[x]; z[E.index((x,y))]=(f*s+b*M/s)/K
        if x: z[ne+x]=f*s; z[ne+n+x]=b*M/s*m[x]      # arrivals after the toll at x
    assert abs(step(z)-z).max()<1e-9*z.max(); st['steady']+=1
    # growth of each off-path detour D: root of (l-1+e(1-phi))(l-1+e(1-beta))=e^2 M^2 phi beta l^(-2j)
    S={q[0]:1.}; s=1.
    for x in q: s*=m[x]; S[x]=s
    phi={x:f*S[x]/(f*S[x]+b*M/S[x]) for x in q[:-1]}
    be_={y:(b*M/(S[y]/m[y]))/(f*S[y]/m[y]+b*M/(S[y]/m[y])) for y in q[1:]}
    e=1-dl; lam=0
    H=nx.DiGraph(G); on=set(q)
    for u in q[:-1]:
        for w in q[1:]:
            if u==w: continue
            Hs=G.subgraph([x for x in V if x not in on or x in(u,w)])
            for D in nx.all_simple_paths(Hs,u,w):
                if len(D)==2:
                    if (u,w) in list(zip(q[:-1],q[1:])): continue
                    lam=max(lam,1-e+e*(phi[u]+be_[w])); continue
                MD=np.prod([m[x] for x in D[1:-1]]); jj=len(D)-2
                g=lambda l:(l-1+e*(1-phi[u]))*(l-1+e*(1-be_[w]))-e*e*MD**2*phi[u]*be_[w]*l**(-2*jj)
                lo,hi=max(1-e*(1-phi[u]),1-e*(1-be_[w]),1e-9),3.
                for _ in range(200):
                    c=(lo+hi)/2
                    if g(c)>0: hi=c
                    else: lo=c
                lam=max(lam,hi)
    if M<mu[best]*(1-1e-9): assert lam>1; st['unstable']+=1
    else: assert lam<1; st['stable']+=1
    if any(True for _ in nx.simple_cycles(G)): st['cyc']+=1
    # nonlinear test: perturb with positive pheromone everywhere, small, run, look at growth/decay
    z2=z.copy(); z2[:ne]+=1e-7*z.max()*rng.uniform(.1,1,ne)
    off=[i for i in range(ne) if z[i]==0]
    if not off: continue
    v0=None
    for t in range(6000):
        z2=step(z2)
        mx=z2[off].max()
        if mx>1e-3*z.max(): break
        if t==3000: v0=mx
    grew=mx>1e-3*z.max()
    if M<mu[best]*(1-1e-9):
        if lam>1.01: assert grew,(lam,mx)
    else:
        assert not grew
        if lam<.995: assert mx<1e-9*z.max(),(lam,mx)
assert st['stable']>runs/4 and st['unstable']>runs/20 and st['cyc']>0,st
print("steady states %d: on the best path %d (all stable), on another path %d (all unstable), networks with a directed cycle %d"%(st['steady'],st['stable'],st['unstable'],st['cyc'])); print("ALL OK")
