# Direct CP-SAT on the graph definition of P(n,t), n=6t: min singleton rainbow k-domination.
import sys
from ortools.sat.python import cp_model
def solve(t,k,tl):
    n=6*t
    V=[('u',i) for i in range(n)]+[('v',i) for i in range(n)]
    adj={x:set() for x in V}
    def add(a,b): adj[a].add(b); adj[b].add(a)
    for i in range(n):
        add(('u',i),('u',(i+1)%n)); add(('u',i),('v',i)); add(('v',i),('v',(i+t)%n))
    M=cp_model.CpModel()
    x={(v,c):M.NewBoolVar('') for v in V for c in range(1,k+1)}
    for v in V:
        M.AddAtMostOne([x[v,c] for c in range(1,k+1)])
        col=sum(x[v,c] for c in range(1,k+1))
        for c in range(1,k+1):
            # if v uncoloured, some neighbour has colour c
            M.Add(sum(x[w,c] for w in adj[v]) >= 1 - col)
    M.Minimize(sum(x.values()))
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1; S.parameters.linearization_level=2
    r=S.Solve(M)
    return S.StatusName(r), S.ObjectiveValue(), S.BestObjectiveBound(), round(S.WallTime(),1)
def f2(t): return 18 if t==3 else 5*t+1+t//8+(t+5)//8
def f3(t):
    if t==3: return 22
    if t%6 in (1,5): return 6*t
    if t%6 in (0,2,4): return 6*t+3
    return 6*t+6
k=int(sys.argv[1]); tl=float(sys.argv[3])
for t in range(int(sys.argv[4]) if len(sys.argv)>4 else 2,int(sys.argv[2])+1):
    st,ob,bd,wt=solve(t,k,tl); print(f"k={k} t={t} {st} obj={ob} bound={bd} formula={(f2 if k==2 else f3)(t)} {wt}s",flush=True)
