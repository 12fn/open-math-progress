# find nominal data for the asymptotic step: for each residue of h mod 4 a window (par,d,m), dyadic theta0, positive nominal pairing
import itertools, json, sys
import numpy as np
from fractions import Fraction as Fr
from ortools.linear_solver import pywraplp
def edges(par,d,m):
    E=[]
    for s in range(m):
        for s2 in range(m):
            i=s+s2-d
            if not 0<=i<=3: continue
            for j in range(4):
                if (j-par-s)%2==0: E.append((s,i,s2,j))
    return E
def maxmin(par,d,m,th):
    E=edges(par,d,m)
    S=pywraplp.Solver.CreateSolver('GLOP')
    x=[S.NumVar(0,S.infinity(),'') for _ in E]
    sl=S.NumVar(0,1,'')
    for s in range(m):
        for j in range(4):
            S.Add(sum(x[k]*((e[0]==s and e[1]==j)+(e[2]==s and e[3]==j)) for k,e in enumerate(E))==th[s]*0.25)
    for j in range(4): S.Add(sum(x[k] for k,e in enumerate(E) if e[3]==j)==0.125)
    for k in range(len(E)): S.Add(x[k]>=sl)
    S.Maximize(sl)
    st=S.Solve()
    if st not in (S.OPTIMAL,S.FEASIBLE): return None
    return sl.solution_value(),[v.solution_value() for v in x]
CASES={0:[(1,2,5),(0,4,6),(1,2,6)],1:[(0,1,4),(0,1,5),(1,3,6)],2:[(0,2,4),(0,2,5),(1,4,6)],3:[(0,3,5),(1,1,5),(0,3,6),(1,5,6)]}
den=int(sys.argv[1]) if len(sys.argv)>1 else 16
out={}
for r in range(4):
    best=None
    for (par,d,m) in CASES[r]:
        # check residue: h = 2 v0 + d, v0 = par mod 2
        assert (2*par+d)%4==r,(r,par,d)
        for t in itertools.product(range(1,den),repeat=m):
            if sum(t)!=den: continue
            # parity equality: sum over classes with v_s != h (mod 2), i.e. par+s != d (mod 2), equals 1/2
            if 2*sum(t[s] for s in range(m) if (par+s-d)%2)!=den: continue
            # mean equality: sum theta_s*s = 0.75 + d/2
            if 4*sum(t[s]*s for s in range(m))!=(3+2*d)*den: continue
            res=maxmin(par,d,m,[x/den for x in t])
            if res is None: continue
            if best is None or res[0]>best[0]: best=(res[0],(par,d,m),t,res[1])
    print('h mod 4 =',r,'best',best[1],'theta0',best[2],'/',den,'min slack %.5f'%best[0],flush=True)
    out[r]={'par':best[1][0],'d':best[1][1],'m':best[1][2],'theta':list(best[2]),'den':den,'x':best[3]}
json.dump(out,open(f'asym_nom_{den}.json','w'))
