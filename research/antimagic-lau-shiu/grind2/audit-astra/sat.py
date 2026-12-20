"""Independent CP-SAT model. No supplied code, palettes, hints or labels."""
from itertools import product
from ortools.sat.python import cp_model
import sys, json
from graph import verify

def run(a,b,m,k=3,seconds=10,seed=1):
    model=cp_model.CpModel()
    q=a*b*(2*m+1)
    def var(hi=q,lo=1):
        return model.new_int_var(lo,hi,"")
    def inc(lst):
        for x,y in zip(lst,lst[1:]): model.add(x<y)
    def bound(y,d):
        # The d edges are distinct.
        model.add(y>=d*(d+1)//2)
        model.add(y<=d*(2*q+1-d)//2)
    rows=[[var() for j in range(1+2*m)] for _ in range(a*b)]
    edges=sum(rows,[])
    model.add_all_different(edges)
    model.add(sum(edges)==q*(q+1)//2)
    pal=[var(q*max(2*b,m+1)) for _ in range(k)]
    inc(pal)
    cols=[]
    ends=[]
    for c in range(a):
        R=rows[c*b:(c+1)*b]
        inc([r[0] for r in R])  # permute rows
        inc(R[0][1::2])        # permute x
        t,u,v=[var(q*max(2*b,m+1)) for _ in range(3)]
        cols.append(t)
        ends.append((u,v))
        if k==3:
            # Three colours on each triangle. Orient every row by increasing endpoint sum.
            flag=[model.new_bool_var('') for _ in pal]
            model.add_exactly_one(flag)
            for i,h in enumerate(flag):
                other=pal[:i]+pal[i+1:]
                for x,y in zip((t,u,v),[pal[i]]+other):model.add(x==y).only_enforce_if(h)
            model.add(t+u+v==sum(pal))
            if c:model.add(t>=cols[c-1]) # permute components
        else:
            # Sufficient pattern only for positive 4-colour searches:
            # common endpoint pair, two possible column colours, one per copy
            model.add(t==pal[2+c%2] if m<2*b else t==pal[c%2])
            model.add(u==pal[0 if m<2*b else 2])
            model.add(v==pal[1 if m<2*b else 3])
        for r in R:
            model.add(r[0]+sum(r[1::2])==u)
            model.add(r[0]+sum(r[2::2])==v)
        for j in range(m):
            model.add(sum(r[2*j+1]+r[2*j+2] for r in R)==t)
        # Redundant linear cuts from the literal edges
        model.add(sum(map(sum,R))*2==m*t+b*(u+v))
        bound(t,2*b)
        bound(sum(r[0] for r in R),b)
        for end in (u,v): bound(b*end,b*(m+1))
    model.add(m*sum(cols)+b*sum(l+r for l,r in ends)==q*(q+1))
    for choice in product(*ends): bound(b*sum(choice),a*b*(m+1))
    solver=cp_model.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=seed
    solver.parameters.max_time_in_seconds=seconds
    status=solver.solve(model)
    print((a,b,m),k,solver.status_name(status),round(solver.wall_time,3),solver.num_branches,end=' ',flush=True)
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        answer=[[solver.value(x) for x in r] for r in rows]
        print(verify(a,b,m,answer,k),flush=True)
        return [a,b,m,answer]
    print(flush=True)
    return solver.status_name(status)

if __name__=='__main__':
    if len(sys.argv)>1:
        run(*map(int,sys.argv[1:]))
    else:
        for m in (2,3,7,4,5,6,8,9,10,11,12,13):
            run(2,3,m)
