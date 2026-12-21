import sys,time,itertools,json
from ortools.sat.python import cp_model
from cover_sat import masks_to_adj, check_graph, residual, k4s, read_file
def solve_cp(adj,workers=1,tl=None):
    n=len(adj);H=residual(adj);blocks=k4s(H)
    m=cp_model.CpModel();x=[m.NewBoolVar('') for _ in blocks]
    edges={}
    for i,bl in enumerate(blocks):
        for p in itertools.combinations(bl,2): edges.setdefault(p,[]).append(x[i])
    ne=sum(len(H[a]) for a in range(n))//2
    if len(edges)<ne: return 'NOCOVER-edge',0
    for v in edges.values(): m.AddExactlyOne(v)
    r=(n-10)//3
    for v in range(n): m.Add(sum(x[i] for i,bl in enumerate(blocks) if v in bl)==r)
    s=cp_model.CpSolver();s.parameters.num_workers=workers
    if tl: s.parameters.max_time_in_seconds=tl
    t=time.time();st=s.Solve(m)
    return s.StatusName(st),time.time()-t
if __name__=='__main__':
    f,line=sys.argv[1],int(sys.argv[2])
    m=read_file(f)[line];adj=masks_to_adj(m);check_graph(adj)
    print(f,line,solve_cp(adj,int(sys.argv[3]) if len(sys.argv)>3 else 1))
