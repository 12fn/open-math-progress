import itertools, numpy as np, sys
from ortools.linear_solver import pywraplp
from lpx import edges
p=[0.25]*4
CASES={0:(1,2,5),1:(0,1,4),2:(0,2,4),3:(0,3,5)}
def lp(par,d,m,th,obj_edge=None,lower=None):
    E=edges(par,d,m)
    S=pywraplp.Solver.CreateSolver('GLOP')
    x=[S.NumVar(0 if lower is None else lower[k],S.infinity(),'') for k in range(len(E))]
    for s in range(m):
        for j in range(4):
            S.Add(sum(x[k]*((e[0]==(s,j))+(e[1]==(s,j))) for k,e in enumerate(E) if (s,j) in e)==th[s]*p[j])
    for j in range(4):
        S.Add(sum(x[k] for k,e in enumerate(E) if e[1][1]==j)==p[j]/2)
    if obj_edge is not None: S.Maximize(x[obj_edge])
    st=S.Solve()
    if st not in (S.OPTIMAL,S.FEASIBLE): return None
    return np.array([v.solution_value() for v in x])
def interior(par,d,m,th):
    E=edges(par,d,m)
    if lp(par,d,m,th) is None: return None
    sols=[]
    for k in range(len(E)):
        s=lp(par,d,m,th,obj_edge=k); sols.append(s)
    x=np.mean(sols,0)
    return E,x
def mats(E,m):
    A=np.zeros((4*m,len(E))); B=np.zeros((4,len(E)))
    for k,(u,w) in enumerate(E):
        A[4*u[0]+u[1],k]+=1; A[4*w[0]+w[1],k]+=1; B[w[1],k]+=1
    return A,B
if __name__=="__main__":
    den=int(sys.argv[1])
    for r,(par,d,m) in CASES.items():
        best=None
        for t in itertools.product(range(0,den+1),repeat=m):
            if sum(t)!=den: continue
            th=[x/den for x in t]
            res=interior(par,d,m,th)
            if res is None: continue
            E,x=res
            sup=[k for k in range(len(E)) if x[k]>1e-9]
            act=[s for s in range(m) if th[s]>0]
            A,B=mats(E,m)
            rows=[4*s+j for s in act for j in range(4)]
            C=np.vstack([A[rows][:,sup],B[:3][:,sup]])
            rk=np.linalg.matrix_rank(C)
            if rk<C.shape[0]: continue
            D=np.diag(x[sup])
            R=D@C.T@np.linalg.inv(C@D@C.T)      # |sup| x (4*len(act)+3)
            # margin: allowed eps such that R*dY >= -x : dY_s = th_s*delta_s, |delta|_inf<=eps
            Rn=np.zeros(len(sup))
            for a_i,s in enumerate(act):
                Rn+=th[s]*np.abs(R[:,4*a_i:4*a_i+4]).sum(1)
            eps=(x[sup]/Rn).min()
            if best is None or eps>best[0]: best=(eps,t,len(sup),x[sup].min())
        print('h mod 4 =',r,'case',(par,d,m),'best theta',best[1],'/',den,'eps %.5f'%best[0],'support',best[2],'min x %.4f'%best[3],flush=True)
