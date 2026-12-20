"""Find new witnesses via CP-SAT on unordered spoke rows, then exact cover on columns."""
from itertools import product
from random import Random
from pathlib import Path
import json
from ortools.sat.python import cp_model as cp
from graph import verify
from palettes import best

def assemble(R,t,b,m):
    # Once the spoke sets are fixed, enumerate all feasible columns,
    # then exact-cover their labels. Break column symmetry by fixing row 0.
    def options(sets):
        for z in product(*sets):yield sum(z),z
    assert len(R)==2*b
    left={}
    for mass,row in options(R[:b]):left.setdefault(mass,[]).append(row)
    domains={z:[] for z in R[0]}
    for mass,row in options(R[b:]):
        for part in left.get(t-mass,[]):
            col=part+row
            domains[part[0]].append((sum(1<<z for z in col),col))
    D=sorted(domains.values(),key=len)
    def solve(i,mask):
        if i==m:return []
        for bits,col in D[i]:
            if bits&mask:continue
            later=solve(i+1,mask|bits)
            if later is not None:return [col]+later
        return None
    return solve(0,0)

def attempt(b,m,goals,seed):
    rng=Random(seed)
    q=len(goals)*b*(2*m+1)
    pool=set(range(1,q+1))
    paths=[]
    for t,u,v in goals:
        total,rem=divmod(b*(u+v)-m*t,2)
        assert not rem
        for _ in range(1000):
            small=[x for x in pool if abs(b*x-total)<b*(b+6)]
            if len(small)<b:return
            xs=rng.sample(small,b-1)
            last=total-sum(xs)
            if last in small and last not in xs:break
        else:return
        paths.append(xs+[last])
        pool.difference_update(paths[-1])
    if len(goals)==2 and b==3:
        return place(pool,rng,b,m,goals,paths,seed)
    # For more copies randomly allocate the spokes to components
    # subject to the exact column total of each component.
    result=[]
    for i,goal in enumerate(goals):
        t=goal[0]
        if i==len(goals)-1:
            select=pool
        else:
            for _ in range(500):
                chosen=set(rng.sample(sorted(pool),2*b*m-2))
                gap=t*m-sum(chosen)
                spare=pool-chosen
                choices=[x for x in sorted(spare) if x<gap-x and gap-x in spare]
                if choices:
                    x=rng.choice(choices)
                    select=chosen|{x,gap-x}
                    break
            else:return
        pool=pool-select
        for k in range(20):
            ans=place(select,rng,b,m,[goal],[paths[i]],seed+k)
            if ans:
                result+=ans
                break
        else:return
    return result

def place(pool,rng,b,m,goals,paths,seed):
    # Binary assignment of labels to rows.
    M=cp.CpModel()
    numbers=sorted(pool)
    rng.shuffle(numbers)
    flags=[]
    for (_,u,v),P in zip(goals,paths):
        for x in P:
            for y in (u,v):
                z=[M.new_bool_var('') for _ in numbers]
                flags.append(z)
                M.add(sum(z)==m)
                M.add(sum(f*n for f,n in zip(z,numbers))==y-x)
    for group in zip(*flags):M.add_exactly_one(group)
    solver=cp.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=seed
    solver.parameters.max_deterministic_time=4 if m in (10,12) else 1
    solver.parameters.linearization_level=2
    status=solver.solve(M)
    if status not in (cp.OPTIMAL,cp.FEASIBLE):return
    sets=[[n for f,n in zip(z,numbers) if solver.value(f)] for z in flags]
    rows=[]
    for c,(t,_,_) in enumerate(goals):
        cols=assemble(sets[c*2*b:(c+1)*2*b],t,b,m)
        if cols is None:return
        for i,x in enumerate(paths[c]):
            rows.append([x]+[v for col in cols for v in col[2*i:2*i+2]])
    return rows

def search(a,b,m,k=3,tries=12):
    if k==3:
        n=(a-1,1,0)
        X,Y,V=best(a,b,m,n)
        if m==10:
            # The central matching totals leave almost no slack on the high spokes.
            from palettes import candidates
            X,Y,V=min(
                candidates(a,b,m,n),key=lambda C:(abs(C[2]-int(7.7*(a*b*(2*m+1)+1))),abs(C[0]-C[1])))
        goals=[(X,Y,V)]*(a-1)+[(Y,X,V)]
    else:
        assert a==2
        q=a*b*(2*m+1)
        C=b*(q+1)
        tot=(q+1)*(m+1)
        x,y=(C-1,C+1) if m%2 else (C+1,C+2)
        if not m%2:tot-=m//2
        goals=[(z,tot//2-3,tot//2+3) for z in (x,y)]
        if m in [12,14]:
            tot=(q+1)*(m+1)
            U=tot//2-3
            goals=[(C,U-1,tot-U),(C,U+1,tot-U)]
    print((a,b,m),k,goals,end=' ',flush=True)
    for seed in range(1,tries+1):
        W=attempt(b,m,goals,seed)
        if W is not None:
            print('found',seed,verify(a,b,m,W,k),flush=True)
            return [a,b,m,W]
    print('no witness in budget',flush=True)
if __name__=='__main__':
    with Path(__file__).with_name('generated.jsonl').open('w') as out:
        for m in (4,5,6,8,9,10,7,3,2,11,12,13,14):
            rec=search(2,3,m,3 if m in (4,5,6,8,9,10) else 4)
            if rec:print(json.dumps(rec,separators=(',',':')),file=out,flush=True)
        rec=search(4,3,7)
        if rec:print(json.dumps(rec,separators=(',',':')),file=out)
