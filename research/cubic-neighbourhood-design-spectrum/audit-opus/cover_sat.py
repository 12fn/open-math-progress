"""Independent exact-cover check: K4-decomposition of complement of G^2 via SAT (CaDiCaL)
and optionally CP-SAT. Own code; does not use the pipeline's solver."""
import sys, random, time, glob, itertools, json
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def masks_to_adj(masks):
    n=len(masks); return [[j for j in range(n) if masks[i]>>j&1] for i in range(n)]

def check_graph(adj):
    n=len(adj)
    for i in range(n):
        assert len(adj[i])==3 and i not in adj[i]
        for j in adj[i]: assert i in adj[j]
    # girth>=5: no triangles, no 4-cycles
    for i in range(n):
        for j in range(i+1,n):
            c=len(set(adj[i])&set(adj[j]))
            assert c<=1
            if j in adj[i]: assert c==0

def residual(adj):
    n=len(adj); sq=[set(adj[i]) for i in range(n)]
    for i in range(n):
        for j in adj[i]: sq[i]|=set(adj[j])
        sq[i].discard(i)
    H=[set(range(n))-sq[i]-{i} for i in range(n)]
    return H

def k4s(H):
    n=len(H); out=[]
    for a in range(n):
        for b in H[a]:
            if b<=a: continue
            cab=H[a]&H[b]
            for c in cab:
                if c<=b: continue
                for d in cab&H[c]:
                    if d<=c: continue
                    out.append((a,b,c,d))
    return out

def solve(adj, want_model=False):
    n=len(adj); H=residual(adj)
    deg=set(len(h) for h in H); assert deg=={n-10}, deg
    blocks=k4s(H)
    edges={}
    for a in range(n):
        for b in H[a]:
            if a<b: edges[(a,b)]=[]
    for idx,(a,b,c,d) in enumerate(blocks):
        for p in itertools.combinations((a,b,c,d),2): edges[p].append(idx+1)
    if any(len(v)==0 for v in edges.values()):
        return False, len(blocks), 0.0, 'uncoverable-edge'
    pool=IDPool(start_from=len(blocks)+1)
    t=time.time()
    with Solver(name='cadical153') as s:
        for lits in edges.values():
            cnf=CardEnc.equals(lits=lits,bound=1,vpool=pool,encoding=EncType.ladder)
            for cl in cnf.clauses: s.add_clause(cl)
        # redundant: each vertex in exactly r blocks (implied); helps propagation
        r=(n-10)//3
        for v in range(n):
            lits=[i+1 for i,bl in enumerate(blocks) if v in bl]
            cnf=CardEnc.equals(lits=lits,bound=r,vpool=pool,encoding=EncType.seqcounter)
            for cl in cnf.clauses: s.add_clause(cl)
        sat=s.solve()
        model=s.get_model() if sat else None
    dt=time.time()-t
    if sat:
        chosen=[blocks[i] for i in range(len(blocks)) if model[i]>0]
        # verify
        cov={}
        for bl in chosen:
            for p in itertools.combinations(bl,2): cov[p]=cov.get(p,0)+1
        assert set(cov)==set(edges) and all(v==1 for v in cov.values())
        return True, len(blocks), dt, chosen
    return False, len(blocks), dt, None

def read_file(fn):
    return [list(map(int,l.split())) for l in open(fn) if l.strip()]

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='sample':
        seed=int(sys.argv[2]); k=int(sys.argv[3]); pat=sys.argv[4]
        rng=random.Random(seed)
        files=sorted(glob.glob(pat))
        sizes={f:sum(1 for _ in open(f)) for f in files}
        tot=sum(sizes.values())
        picks=sorted(rng.sample(range(tot),k))
        # map
        res=[]; acc=0; fi=0
        cache={}
        for p in picks:
            while p>=acc+sizes[files[fi]]: acc+=sizes[files[fi]]; fi+=1
            f=files[fi]
            if f not in cache: cache={f:read_file(f)}
            m=cache[f][p-acc]
            assert len(m)==28
            adj=masks_to_adj(m); check_graph(adj)
            sat,nb,dt,info=solve(adj)
            print(json.dumps({'file':f,'line':p-acc,'sat':sat,'k4s':nb,'sec':round(dt,3),'info':info if not sat else 'FOUND'}),flush=True)
            if sat: print('FOUND',m,info,flush=True)
