"""(a) free-weight ILP recount of the 5- and 7-type supplementary games
(b) exact counts for the paper's own Prop 3.6/3.7 games  (c) small three-block t=5 games beating 3"""
import itertools, math, time
from ortools.sat.python import cp_model
from audit_family import blocks, ntypes, exact
def optima(ks,ws,s,Q,enum=True):
    size=[1]*len(s)+list(ks); ref=list(s)+list(ws); tot=sum(a*b for a,b in zip(size,ref))
    m=cp_model.CpModel(); q=m.NewIntVar(0,2*Q,'q'); w=[m.NewIntVar(0,2*tot//k,f'w{i}') for i,k in enumerate(size)]
    nw=nl=0
    small=min(ws)
    # minimal winners / maximal losers: solve for last block count
    L=len(size)
    for p in itertools.product(*(range(k+1) for k in size)):
        v=sum(a*b for a,b in zip(p,ref))
        if v>=Q:
            if all(p[i]==0 or v-ref[i]<Q for i in range(L)): m.Add(sum(a*b for a,b in zip(p,w) if a)>=q); nw+=1
        elif all(p[i]==size[i] or v+ref[i]>=Q for i in range(L)): m.Add(sum(a*b for a,b in zip(p,w) if a)<=q-1); nl+=1
    obj=sum(a*b for a,b in zip(size,w))
    m.Minimize(obj); s1=cp_model.CpSolver(); s1.parameters.num_workers=2; s1.parameters.max_time_in_seconds=300
    r=s1.Solve(m); best=s1.ObjectiveValue(); st=s1.StatusName(r)
    m.ClearObjective(); m.Add(obj==int(best))
    class C(cp_model.CpSolverSolutionCallback):
        def __init__(self): super().__init__(); self.r=set()
        def on_solution_callback(self): self.r.add(tuple(self.Value(v) for v in [q]+w))
    c=C(); s2=cp_model.CpSolver(); s2.parameters.enumerate_all_solutions=True; s2.parameters.num_workers=1; s2.parameters.max_time_in_seconds=300
    r2=s2.Solve(m,c); return st,int(best),tot,s2.StatusName(r2),c.r,nw,nl
if __name__=='__main__':
    for ks,s in (((13,21,8),[787,1397]),((34,55,21),[5568,6724,11619,15359])):
        Q=math.prod(ks); ws=[Q//k for k in ks]
        if len(s)==2:
            st,b,t,st2,R,nw,nl=optima(ks,ws,s,Q); print('ILP free weights',ks,st,'min',b,'ref total',t,st2,'optima',len(R),flush=True)
        else:
            o,_,_=exact(ks,s); # verify each row directly, and exactness by ILP on individuals only
            from audit_family import sig
            bits=blocks(ks,ws,Q+1); base=sig(bits,Q,s); assert all(sig(bits,Q,u)==base for u in o)
            # brute-force cross-check: walk all vectors within coordinatewise +-c box (c+1 width bound)
            print('7-type: rows',len(set(o)),'all same game; ranges',[(min(u[i] for u in o),max(u[i] for u in o)) for i in range(4)])
            at=[x for x in range(Q+1) if bits>>x&1]; import bisect
            m=cp_model.CpModel(); w=[m.NewIntVar(0,Q,f'{i}') for i in range(4)]; m.Add(sum(w)==Q)
            for e in itertools.product((0,1),repeat=4):
                if 0<sum(e)<4:
                    i=bisect.bisect_left(at,Q-sum(x for x,y in zip(s,e) if y)); x=sum(a for a,y in zip(w,e) if y)
                    m.Add(x+at[i]>=Q); m.Add(x+at[i-1]<=Q-1)
            class C(cp_model.CpSolverSolutionCallback):
                def __init__(self): super().__init__(); self.r=set()
                def on_solution_callback(self): self.r.add(tuple(self.Value(v) for v in w))
            c=C(); s2=cp_model.CpSolver(); s2.parameters.enumerate_all_solutions=True; s2.parameters.num_workers=1
            print('   CP-SAT recount',s2.StatusName(s2.Solve(m,c)),len(c.r),c.r==set(o),flush=True)
    print('paper games')
    T=[(11,13,(93,97,106)),(13,17,(157,161,174)),(11,19,(141,157,160,179)),(17,19,(249,251,253,268,287)),(17,29,(389,396,401,418,430,447)),(29,31,(746,750,752,777,779,808,810))]
    for a,b,l in T:
        Q=a*b; s=[Q-l[0]-1]+[Q-x for x in l[1:]]
        ks,ws=(a,b),(b,a)
        if (1<<len(s))*(a+1)*(b+1)<200000:
            st,bb,t,st2,R,nw,nl=optima(ks,ws,s,Q); print(' a,b',a,b,'types',ntypes(ks,ws,s,Q),'min',bb,'ref',t,st,st2,'optima',len(R),flush=True)
    # small three block games with 2 individuals: pairwise coprime sizes and a loser at Q-1 with counts strictly inside
    res=[]
    for n in range(8,45):
        for c in range(2,n):
            for b in range(c+1,n):
                a=n-2-c-b
                if a<=b or any(math.gcd(x,y)>1 for x,y in((a,b),(b,c),(a,c))): continue
                Q=a*b*c; ks=(a,b,c); ws=(b*c,a*c,a*b); bits=blocks(ks,ws,Q+1)
                if not bits>>(Q-1)&1: continue
                # runs of h where neither h nor Q-h attainable
                run=0;best=(0,0)
                for h in range(1,Q//2+1):
                    if not (bits>>h&1) and not (bits>>(Q-h)&1): run+=1; best=max(best,(run+1,h))
                    else: run=0
                if best[0]>3:
                    k,h=best; s=[h-k+2,Q-(h-k+2)]
                    o,_,_=exact(ks,s); nt=ntypes(ks,ws,s,Q)
                    if nt==5 and len(o)>3: res.append((n,ks,Q,s,len(o)))
        if len(res)>=3: break
    print('small five-type three-block games beating 3:',res[:6])
