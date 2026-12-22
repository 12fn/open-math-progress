"""Referee's own check of the 45-voter example. Shares no code with the package.
 1. voter-level types by subset-sum bitsets over the actual 45 voters
 2. exact rational dual certificate for total>=5168, checked symbolically
 3. ILP (CP-SAT) with ALL maximal-loser/minimal-winner constraints, free quota,
    free weights: minimum, and enumeration of every optimum.
    Lower bound and enumeration do not use the author's forced block weights."""
import sys, itertools, time
from fractions import Fraction as F
import sympy as sp
from ortools.sat.python import cp_model

Q=1292; size=[1,1,1,1,1,4,17,19]; ref=[93,161,313,320,405,323,76,68]
voters=[w for w,k in zip(ref,size) for _ in range(k)]
assert len(voters)==45 and sum(voters)==5168

def reach(ws):
    b=1
    for w in ws: b|=b<<w
    return b
def same(i,j):
    """true iff i,j interchangeable: no subset sum of others in [Q-hi,Q-lo)"""
    lo,hi=sorted((voters[i],voters[j]))
    b=reach([w for k,w in enumerate(voters) if k not in (i,j)])
    return not (b>>(Q-hi)) & ((1<<(hi-lo))-1)
cls=[]
for i in range(45):
    for c in cls:
        if same(c[0],i): c.append(i); break
    else: cls.append([i])
print('types from voter-level game:',len(cls),[len(c) for c in cls])
assert [len(c) for c in cls]==size
assert all(same(i,j)==(any(i in c and j in c for c in cls)) for i in range(45) for j in range(i))

# dual certificate
q,X,Y,Z,*u=sp.symbols('q X Y Z u1:6')
tot=4*X+17*Y+19*Z+sum(u)
slack=[4*X-q,17*Y-q,19*Z-q,sum(u)-q,(q-1)-(X+2*Y+12*Z)]    # all >=0 in any representation
lam=[1+4*323,1+4*152,1+4*816,1,4*1292]
assert sp.expand(sum(a*b for a,b in zip(lam,slack))+5168-tot)==0
print('dual certificate: total-5168 is a nonnegative combination of',len(lam),'game constraints')

prof=list(itertools.product(*(range(k+1) for k in size)))
val={p:sum(a*b for a,b in zip(p,ref)) for p in prof}
minw=[p for p in prof if val[p]>=Q and all(p[i]==0 or val[p]-ref[i]<Q for i in range(8))]
maxl=[p for p in prof if val[p]<Q and all(p[i]==size[i] or val[p]+ref[i]>=Q for i in range(8))]
print('profiles',len(prof),'minimal winners',len(minw),'maximal losers',len(maxl))

def model(ub):
    m=cp_model.CpModel()
    q=m.NewIntVar(0,ub,'q'); w=[m.NewIntVar(0,ub//k,f'w{i}') for i,k in enumerate(size)]
    for p in minw: m.Add(sum(a*b for a,b in zip(p,w) if a)>=q)
    for p in maxl: m.Add(sum(a*b for a,b in zip(p,w) if a)<=q-1)
    return m,q,w
m,q_,w=model(6000); m.Minimize(sum(a*b for a,b in zip(size,w)))
s=cp_model.CpSolver(); s.parameters.num_workers=2
r=s.Solve(m); print('ILP',s.StatusName(r),s.ObjectiveValue(),s.BestObjectiveBound())
assert r==cp_model.OPTIMAL and s.ObjectiveValue()==5168
m,q_,w=model(6000); m.Add(sum(a*b for a,b in zip(size,w))==5168)
class C(cp_model.CpSolverSolutionCallback):
    def __init__(self): super().__init__(); self.r=[]
    def on_solution_callback(self): self.r.append(tuple(self.Value(v) for v in [q_]+w))
c=C(); s=cp_model.CpSolver(); s.parameters.enumerate_all_solutions=True; s.parameters.num_workers=1
r=s.Solve(m,c); print('enumeration',s.StatusName(r),len(c.r),len(set(c.r)))
assert r==cp_model.OPTIMAL and len(set(c.r))==32
# every row is the same game at the voter level (full profile outcomes)
for row in c.r:
    assert all((sum(a*b for a,b in zip(p,row[1:]))>=row[0])==(val[p]>=Q) for p in prof)
import json,pathlib
cert=json.loads((pathlib.Path(__file__).parent.parent/'certificate.json').read_text())
assert {tuple([1292]+x) for x in cert}==set(c.r); print('identical to certificate.json: True')
