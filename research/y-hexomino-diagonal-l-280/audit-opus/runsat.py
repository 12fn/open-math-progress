import sys, time, threading, multiprocessing as mp
sys.path.insert(0,'.')
from yaudit import *
from pysat.solvers import Cadical153

def solve(job):
    kind,a,b,tl=job
    t0=time.time()
    if kind=='tip':
        w,r=a,b
        cells={(x,y) for x in range(w) for y in range(r+4)}
        must={(x,y) for x,y in cells if y<r}
    else:
        w,W=a,b; cells=Lcells(W,w); must=None
    cnf,P=build(cells,must)
    if cnf is None: return (kind,a,b,'UNSAT-trivial',0.0,len(P))
    s=Cadical153(bootstrap_with=cnf.clauses)
    tm=threading.Timer(tl,lambda: s.interrupt()); tm.start()
    res=s.solve_limited(expect_interrupt=True)
    tm.cancel()
    if res is True:
        m=set(l for l in s.get_model() if l>0)
        chosen=[P[i-1] for i in range(1,len(P)+1) if i in m]
        # independent re-check of SAT model
        cov=[c for pl in chosen for c in pl]
        ok=len(cov)==len(set(cov)) and (set(cov)>= (must if must else cells))
        out='SAT' + ('' if ok else '-BADMODEL')
    elif res is False: out='UNSAT'
    else: out='TIMEOUT'
    s.delete()
    return (kind,a,b,out,round(time.time()-t0,1),len(P))

if __name__=='__main__':
    jobs=[]
    for line in open(sys.argv[1]):
        k,a,b,tl=line.split(); jobs.append((k,int(a),int(b),float(tl)))
    with mp.Pool(4) as pool:
        for r in pool.imap_unordered(solve,jobs):
            print(*r,flush=True)
