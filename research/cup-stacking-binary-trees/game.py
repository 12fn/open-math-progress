# Abstract merging game ILP: shave bottom K+1 layers of T_h.
import sys, pickle, time, json
from ortools.sat.python import cp_model
def solve_game(h,K,b0=1,kmax=3,L1=30,tl=60,pops=None,Lmax=None,workers=8,minimize=False):
    P=pickle.load(open(f"blocks{K}.pkl","rb"))
    opts=[p for p in P if all(a+j<=h for a,j in p)]
    if pops is not None: opts=[p for p in opts if pops(p)]
    L0=K+b0
    if Lmax is None: Lmax=min(h,(h+2*K)//2+1)
    types=[(a,j) for j in range(K+1) for a in range(1,h-j+1)]
    m=cp_model.CpModel()
    BIG=2**(L1+K+2)
    c={o:m.NewIntVar(0,2**b0,'') for o in opts}
    m.Add(sum(c.values())==2**b0)
    X={}
    X[L0]={t:sum(c[o]*o.count(t) for o in opts) for t in types}
    U={}
    for L in range(L0+1,Lmax+1):
        rec={t:[] for t in types}; mov={t:[] for t in types}; cre={t:[] for t in types}
        for (b,j) in types:
            for i in range(K+1):
                a=2*L-j-i
                if a<1 or (a,i) not in rec: continue
                for k in range(1,kmax+1):
                    if b+k*a>h-j: break
                    u=m.NewIntVar(0,BIG,''); U[L,(b,j),i,k]=u
                    rec[(b,j)].append(u); mov[(a,i)].append(k*u); cre[(b+k*a,j)].append(u)
        f=2 if L<=L1 else 1
        X[L]={}
        for t in types:
            used=sum(rec[t])+sum(mov[t])
            if rec[t] or mov[t]: m.Add(used<=X[L-1][t])
            if rec[t] or mov[t] or cre[t]:
                v=m.NewIntVar(0,BIG*4,''); m.Add(v==f*(X[L-1][t]-used+sum(cre[t]))); X[L][t]=v
            else:
                if f==1: X[L][t]=X[L-1][t]
                else:
                    v=m.NewIntVar(0,BIG*4,''); m.Add(v==2*X[L-1][t]); X[L][t]=v
    for (a,j) in types:
        if a+j!=h: m.Add(X[Lmax][(a,j)]==0)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return 'INFEASIBLE' if st==cp_model.INFEASIBLE else 'UNK'
    sol={'h':h,'K':K,'L0':L0,'L1':L1,'Lmax':Lmax,
         'base':[[list(map(list,o)),s.Value(c[o])] for o in opts if s.Value(c[o])],
         'steps':[[L,list(t),i,k,s.Value(u)] for (L,t,i,k),u in U.items() if s.Value(u)]}
    return sol
if __name__=="__main__":
    K=int(sys.argv[1]); h0=int(sys.argv[2]); h1=int(sys.argv[3]); b0=int(sys.argv[4]) if len(sys.argv)>4 else 1
    tl=float(sys.argv[5]) if len(sys.argv)>5 else 60
    for h in range(h0,h1+1):
        t0=time.time(); r=solve_game(h,K,b0=b0,tl=tl)
        if isinstance(r,str): print(h,r,f"{time.time()-t0:.1f}s",flush=True)
        else:
            print(h,'OK',f"{time.time()-t0:.1f}s",'base',r['base'],'steps',sorted(r['steps']),flush=True)
            json.dump(r,open(f"sched/K{K}_h{h}.json","w"))
