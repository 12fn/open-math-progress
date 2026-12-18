# Abstract merging game ILP (windowed types): shave bottom K+1 layers of T_h.
import sys, pickle, time, json, os
from ortools.sat.python import cp_model
_P={}
def blocks(K):
    if K not in _P: _P[K]=pickle.load(open(f"blocks{K}.pkl","rb"))
    return _P[K]
def allowed_sizes(h,K,small,win):
    S=set(range(1,min(h,small)+1))
    t=h
    while t>small//2:
        for a in range(max(1,t-win-K),min(h,t+win)+1): S.add(a)
        t2=t//2
        for a in range(max(1,(t+1)//2-win-K),min(h,(t+1)//2+win)+1): S.add(a)
        t=t2
    return S
def solve_game(h,K,b0=1,kmax=2,L1=28,tl=60,small=40,win=6,workers=8,maxobj=None,Lcap=None,minfrac=None):
    P=blocks(K)
    opts=[p for p in P if all(a+j<=h for a,j in p) and (maxobj is None or len(p)<=maxobj)]
    L0=K+b0
    Lmax=min(h,(h+2*K)//2+1)
    if Lcap is not None: Lmax=min(Lmax,Lcap)
    S=allowed_sizes(h,K,small,win)
    types=[(a,j) for j in range(K+1) for a in sorted(S) if a+j<=h]
    T=set(types)
    opts=[p for p in opts if all(t in T for t in p)]
    m=cp_model.CpModel()
    BIG=2**(L1+K+3)
    c={o:m.NewIntVar(0,2**b0,'') for o in opts}
    m.Add(sum(c.values())==2**b0)
    cur={}
    for o in opts:
        for t in set(o): cur.setdefault(t,[]).append(c[o]*o.count(t))
    cur={t:sum(v) for t,v in cur.items()}
    U={}
    for L in range(L0+1,Lmax+1):
        rec={}; mov={}; cre={}
        for (b,j) in cur:   # receivers must currently possibly exist
            for i in range(K+1):
                a=2*L-j-i
                if a<1 or (a,i) not in cur: continue
                for k in range(1,kmax+1):
                    if (b+k*a,j) not in T: continue
                    u=m.NewIntVar(0,BIG,''); U[L,(b,j),i,k]=u
                    rec.setdefault((b,j),[]).append(u); mov.setdefault((a,i),[]).append(k*u); cre.setdefault((b+k*a,j),[]).append(u)
        f=2 if L<=L1 else 1
        new={}
        for t in set(cur)|set(cre):
            base=cur.get(t,0)
            used=sum(rec.get(t,[]))+sum(mov.get(t,[]))
            if t in rec or t in mov: m.Add(used<=base)
            v=m.NewIntVar(0,BIG*8,''); m.Add(v==f*(base-used+sum(cre.get(t,[])))); new[t]=v
        cur=new
    fin=[]
    for (a,j),v in cur.items():
        if a+j!=h: m.Add(v==0)
        else: fin.append(v)
    if minfrac is not None:
        assert len(fin)==K+1
        for v in fin: m.Add(minfrac[1]*v>=minfrac[0]*sum(fin))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return 'INFEASIBLE' if st==cp_model.INFEASIBLE else 'UNK'
    return {'h':h,'K':K,'L0':L0,'L1':L1,'Lmax':Lmax,
         'base':[[list(map(list,o)),s.Value(c[o])] for o in opts if s.Value(c[o])],
         'steps':sorted([L,list(t),i,k,s.Value(u)] for (L,t,i,k),u in U.items() if s.Value(u))}
if __name__=="__main__":
    K=int(sys.argv[1]); h0=int(sys.argv[2]); h1=int(sys.argv[3]); b0=int(sys.argv[4]); tl=float(sys.argv[5])
    extra=eval(sys.argv[6]) if len(sys.argv)>6 else {}
    os.makedirs("sched",exist_ok=True)
    for h in range(h0,h1+1):
        fn=f"sched/K{K}_h{h}.json"
        if os.path.exists(fn): continue
        t0=time.time(); r=solve_game(h,K,b0=b0,tl=tl,**extra)
        if isinstance(r,str): print(h,K,r,f"{time.time()-t0:.1f}s",flush=True)
        else:
            print(h,K,'OK',f"{time.time()-t0:.1f}s",'nsteps',len(r['steps']),flush=True)
            json.dump(r,open(fn,"w"))
