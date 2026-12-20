# Independent SAT exhaustion for diagonal L boards B(W,w) with the order-76 heptomino.
import sys, time, json, multiprocessing as mp
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
T=[(0,0),(1,0),(2,0),(3,0),(4,0),(1,1),(2,1)]
def orients():
    out=set()
    for sx in (1,-1):
        for sy in (1,-1):
            for sw in (0,1):
                c=[((y if sw else x)*sx,(x if sw else y)*sy) for x,y in T]
                mx=min(a for a,b in c); my=min(b for a,b in c)
                out.add(tuple(sorted((a-mx,b-my) for a,b in c)))
    return sorted(out)
OR=orients()
def candidates(limit=945):
    res=[]
    for W in range(2,2*limit):
        for w in range(1,W):
            A=w*(2*W-w)
            if A<=limit and A%7==0: res.append((A,W,w))
    return sorted(res)
def build(W,w):
    cells=[(x,y) for x in range(W) for y in range(W) if x<w or y<w]
    idx={c:i for i,c in enumerate(cells)}
    pl=[]
    for o in OR:
        for x in range(W):
            for y in range(W):
                s=[(x+a,y+b) for a,b in o]
                if all(c in idx for c in s): pl.append(tuple(idx[c] for c in s))
    return cells,idx,pl
def solve(args):
    W,w,enum,tl=args
    t0=time.time()
    cells,idx,pl=build(W,w)
    cov=[[] for _ in cells]
    for i,p in enumerate(pl):
        for c in p: cov[c].append(i+1)
    if any(not l for l in cov): return (W,w,0,'uncoverable',time.time()-t0)
    top=len(pl); cl=[]
    for l in cov:
        cl.append(l)
        e=CardEnc.atmost(l,1,top_id=top,encoding=EncType.seqcounter if len(l)>6 else EncType.pairwise)
        if e.nv>top: top=e.nv
        cl.extend(e.clauses)
    s=Solver(name='cadical195',bootstrap_with=cl)
    n=0
    while True:
        r=s.solve()
        if not r: break
        n+=1
        m=s.get_model(); chosen=[v for v in range(1,len(pl)+1) if m[v-1]>0]
        if not enum: break
        s.add_clause([-v for v in chosen])
    s.delete()
    return (W,w,n,'ok',round(time.time()-t0,2))
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='list':
        c=candidates(); print(len([x for x in c if x[0]<945]),len([x for x in c if x[0]==945]))
        for x in c: print(*x)
    else:
        lo,hi=int(sys.argv[2]),int(sys.argv[3]); enum=(mode=='enum')
        jobs=[(W,w,enum,None) for A,W,w in candidates() if lo<=A<=hi]
        jobs.sort(key=lambda j:-(j[1]**2-(j[1]-j[0])**2) if False else 0)
        with mp.Pool(int(sys.argv[4]) if len(sys.argv)>4 else 4) as P:
            for r in P.imap_unordered(solve,jobs):
                print(*r,flush=True)
