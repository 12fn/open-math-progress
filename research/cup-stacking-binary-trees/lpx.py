# LP exploration of multi-class pairing. Classes s=0..m-1 have weights v0+s; h = 2*v0 + d.
# mover (s,i) -> receiver (s',j) allowed iff i = s+s'-d in 0..3 and j = v0+s (mod 2).  Result: final of kind j.
from ortools.linear_solver import pywraplp
def edges(par,d,m):
    E=[]
    for s in range(m):
        for s2 in range(m):
            i=s+s2-d
            if not 0<=i<=3: continue
            for j in range(4):
                if (j-par-s)%2==0: E.append(((s,i),(s2,j)))
    return E
def solve(par,d,m,F,target=None,tol=0.0,tau_fixed=None,maximize_slack=False):
    """F[s] = kind distribution of class s. target = desired output distribution (or None). returns (tau,x,out) or None"""
    E=edges(par,d,m)
    S=pywraplp.Solver.CreateSolver('GLOP')
    x=[S.NumVar(0,S.infinity(),'') for _ in E]
    tau=[S.NumVar(0,1,'') for _ in range(m)]
    S.Add(sum(tau)==1)
    if tau_fixed:
        for s in range(m): S.Add(tau[s]==tau_fixed[s])
    for s in range(m):
        for j in range(4):
            inc=[x[k]*((e[0]==(s,j))+(e[1]==(s,j))) for k,e in enumerate(E) if (s,j) in e]
            S.Add(sum(inc)==tau[s]*F[s][j])
    out=[sum(x[k] for k,e in enumerate(E) if e[1][1]==j) for j in range(4)]
    sl=S.NumVar(0,1,'')
    if target is not None:
        for j in range(4):
            S.Add(2*out[j]-target[j]<=tol); S.Add(2*out[j]-target[j]>=-tol)
    if maximize_slack:
        for k in range(len(E)): S.Add(x[k]>=sl)
        S.Maximize(sl)
    st=S.Solve()
    if st not in (S.OPTIMAL,S.FEASIBLE): return None
    return [t.solution_value() for t in tau],{E[k]:x[k].solution_value() for k in range(len(E)) if x[k].solution_value()>1e-12},[2*o.solution_value() for o in out],sl.solution_value()
if __name__=="__main__":
    p=[0.25]*4
    for m in (2,3,4,5):
        for par in (0,1):
            for d in range(-1,2*m+2):
                E=edges(par,d,m)
                if not E: continue
                r=solve(par,d,m,[p]*m,target=p)
                r2=solve(par,d,m,[p]*m,target=p,maximize_slack=True) if r else None
                print('m',m,'par',par,'d',d,'edges',len(E),'feasible' if r else '-', ('tau '+str([round(t,3) for t in r[0]])+' slack %.4f'%r2[3]) if r else '')
