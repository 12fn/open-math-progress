# SEARCH CODE (untrusted): integer program for low-level shave certificates (Definition 3.1 of ../proof.md).
# Finds: bottom K+1 layers of T_Lmax -> objects all of weight w, with Lmax <= Lcap.
import sys, pickle, time, json, os
from ortools.sat.python import cp_model
_P={}
def blocks(K):
    if K not in _P: _P[K]=pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),f"../blocks{K}.pkl"),"rb"))
    return _P[K]
def solve_game(w,K,Lcap,b0=1,kmax=4,tl=60,workers=6,maxobj=None):
    P=blocks(K)
    opts=[p for p in P if all(a+j<=w for a,j in p) and (maxobj is None or len(p)<=maxobj)]
    L0=K+b0
    if L0>Lcap: return 'INFEASIBLE'
    types=[(a,j) for j in range(K+1) for a in range(1,w-j+1)]
    T=set(types)
    m=cp_model.CpModel()
    c={o:m.NewIntVar(0,2**b0,'') for o in opts}
    m.Add(sum(c.values())==2**b0)
    cur={}
    for o in opts:
        for t in set(o): cur.setdefault(t,[]).append(c[o]*o.count(t))
    cur={t:sum(v) for t,v in cur.items()}
    U={}
    for L in range(L0+1,Lcap+1):
        BIG=2**(L-K+K+1)
        rec={}; mov={}; cre={}
        for (b,j) in cur:
            for i in range(K+1):
                a=2*L-j-i
                if a<1 or (a,i) not in cur: continue
                for k in range(1,kmax+1):
                    if (b+k*a,j) not in T: continue
                    u=m.NewIntVar(0,BIG,''); U[L,(b,j),i,k]=u
                    rec.setdefault((b,j),[]).append(u); mov.setdefault((a,i),[]).append(k*u); cre.setdefault((b+k*a,j),[]).append(u)
        new={}
        for t in set(cur)|set(cre):
            base=cur.get(t,0)
            used=sum(rec.get(t,[]))+sum(mov.get(t,[]))
            if t in rec or t in mov: m.Add(used<=base)
            v=m.NewIntVar(0,BIG*8,''); m.Add(v==2*(base-used+sum(cre.get(t,[])))); new[t]=v
        cur=new
    for (a,j),v in cur.items():
        if a+j!=w: m.Add(v==0)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return 'INFEASIBLE' if st==cp_model.INFEASIBLE else 'UNK'
    steps=sorted([L,list(t),i,k,s.Value(u)] for (L,t,i,k),u in U.items() if s.Value(u))
    Lmax=max([L0]+[x[0] for x in steps])
    # population after Lmax is all weight w already? only if no later steps; pad: later levels just double
    return {'h':w,'K':K,'L0':L0,'L1':10**6,'Lmax':Lmax,
         'base':[[list(map(list,o)),s.Value(c[o]),[list(mm) for mm in P[o]]] for o in opts if s.Value(c[o])],
         'steps':steps}
def find(w,K,Lcap,tl=60,verbose=True):
    fn=f"sc/s_w{w}_K{K}_L{Lcap}.json"
    if os.path.exists(fn): return 'cached'
    res='INFEASIBLE'
    for b0 in (1,2,3):
        if K+b0>Lcap: continue
        t0=time.time(); r=solve_game(w,K,Lcap,b0=b0,tl=tl)
        if not isinstance(r,str):
            json.dump(r,open(fn,'w')); return f'OK b0={b0} {time.time()-t0:.0f}s'
        if r=='UNK': res='UNK'
    return res
if __name__=="__main__":
    tl=float(sys.argv[1]); K=int(sys.argv[2])
    for spec in sys.argv[3:]:
        w,L=map(int,spec.split(':'))
        t0=time.time(); print(w,K,L,find(w,K,L,tl),f"{time.time()-t0:.0f}s",flush=True)
