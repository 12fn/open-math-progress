"""Search the small rank permutations with no input arrays."""
from ortools.sat.python import cp_model as cp
import json
from pathlib import Path
def find(a):
    n=3*a
    M=cp.CpModel()
    t,r,s=[[M.new_int_var(0,n-1,'') for i in range(n)] for _ in range(3)]
    for L in [t,r,s]:M.add_all_different(L)
    for i in range(n):
        M.add_abs_equality(3,t[i]+r[i]-2*s[i])
        if i%3:M.add(t[i]>t[i-1])
        elif i:M.add(t[i]>t[i-3])
    for j in range(0,n,3):
        I=range(j,j+3)
        M.add(sum(t[i]+r[i] for i in I)==3*(n-1))
        M.add(sum(r[i]-s[i] for i in I)==0)
    # Search with one triple per band per row for symmetry reduction.
    for i in range(n):
        for col in (t,r,s):M.add_linear_constraint(col[i],(i%3)*a,(i%3+1)*a-1)
    solver=cp.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.max_time_in_seconds=30
    assert solver.solve(M) in [cp.OPTIMAL,cp.FEASIBLE]
    return [[[solver.value(L[i]) for L in (t,r,s)] for i in range(j,j+3)] for j in range(0,n,3)]
if __name__=='__main__':
    ans={a:find(a) for a in [4,8]}
    print(ans)
    Path(__file__).with_name('stars.json').write_text(json.dumps(ans)+'\n')
