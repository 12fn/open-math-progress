# Independent generic CP-SAT: does a(bP2 v O_m) have a local antimagic labelling with <=3 distinct vertex sums?
# Optional case split: xcol = colour index of vertex x_0 in each copy (exhaustive over 3^a, a complete split).
import sys, itertools
from ortools.sat.python import cp_model
a,b,m=map(int,sys.argv[1:4]); tl=float(sys.argv[4]); split=sys.argv[5] if len(sys.argv)>5 else None
V=[(c,t,i) for c in range(a) for t in 'uv' for i in range(b)]+[(c,'x',j) for c in range(a) for j in range(m)]
E=[]
for c in range(a):
    for i in range(b):
        E.append(((c,'u',i),(c,'v',i)))
        for j in range(m): E+= [((c,'u',i),(c,'x',j)),((c,'v',i),(c,'x',j))]
q=len(E); Q=q*(q+1)//2
M=cp_model.CpModel()
f=[M.NewIntVar(1,q,f"f{k}") for k in range(q)]; M.AddAllDifferent(f)
inc={v:[] for v in V}
for k,(x,y) in enumerate(E): inc[x].append(k); inc[y].append(k)
s={v:M.NewIntVar(0,q*q,str(v)) for v in V}
for v in V: M.Add(s[v]==sum(f[k] for k in inc[v]))
for x,y in E: M.Add(s[x]!=s[y])
col=[M.NewIntVar(0,q*q,f"c{k}") for k in range(3)]
M.Add(col[0]<=col[1]); M.Add(col[1]<=col[2])
z={}
for v in V:
    zs=[M.NewBoolVar("") for k in range(3)]; M.AddExactlyOne(zs)
    for k in range(3): M.Add(s[v]==col[k]).OnlyEnforceIf(zs[k])
    z[v]=zs
M.Add(sum(s.values())==2*Q)  # redundant
if split:
    for c,ch in enumerate(split): M.Add(z[(c,'x',0)][int(ch)]==1)
if len(sys.argv)>7 and sys.argv[7]=='implied':
    # implied constraints, each a one-line consequence of adjacency (u_i~v_i, both ~ every x_j; x_j ~ u_0,v_0):
    # (i) every x_j has the same colour index as x_0 in its copy; (ii) s(u_i)+s(v_i) = sum of the two other colour values.
    for c,ch in enumerate(split):
        k=int(ch); o=[j for j in range(3) if j!=k]
        for j in range(m): M.Add(z[(c,'x',j)][k]==1)
        for i in range(b): M.Add(s[(c,'u',i)]+s[(c,'v',i)]==col[o[0]]+col[o[1]])
S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=int(sys.argv[6]) if len(sys.argv)>6 else 2
r=S.Solve(M); print(a,b,m,split,S.StatusName(r),round(S.WallTime(),1),flush=True)
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE): print(sorted({S.Value(s[v]) for v in V}))
