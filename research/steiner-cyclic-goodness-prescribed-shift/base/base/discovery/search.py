"""Search for finite substitutions on an affine family of difference triples.
Evaluate at a large parameter so slope and intercept can be packed together.
"""
from itertools import combinations
from collections import defaultdict
def build(r,h,p=1,S=0,U=0,g=0,rev=False,radius=1,low=0):
    t=p*1000+h
    s,u=t+S,t+U
    v=18*t+r;H=v//2; N=H-2*s
    q=v//3 if v%3==0 else None
    universe=set(range(s+1,N+1))
    universe.discard(q)
    rows=[]
    for j in range(2*u+1):
        x=s+1+j
        y=s+2*u+2+g+(j+u+rev)%(2*u+1)
        z=x+y
        if all(d in universe for d in (x,y,z)):
            universe.difference_update((x,y,z))
            if min(j%1000,1000-j%1000)<=radius: rows.append((x,y,z))
    extra=sorted(universe)
    for row in rows: universe.update(row)
    opts=[]
    for x,y in combinations(sorted(universe),2):
        if x+y<5*t+low:continue
        z=min(x+y,v-x-y)
        if y<z and z in universe: opts.append((x,y,z))
    return rows, extra, opts

def pretty(ts):
    def f(x):return '%d/%d'%((x+500)//1000,(x+500)%1000-500)
    return ' | '.join(' '.join(map(f,a)) for a in ts)
def solve(rows,extra,opts,cap):
    pool={x for a in rows+[extra] for x in a}
    idx=defaultdict(list)
    for o in opts:
        for x in o:idx[x].append(o)
    def rec(ans):
        nonlocal cap
        if not pool:return ans
        cap-=1
        if cap<=0:return
        best=None
        for x in pool:
            opt=[a for a in idx[x] if all(i in pool for i in a)]
            if not opt:return
            if best is None or len(opt)<len(best):
                best=opt
                if len(best)==1:break
        for a in best:
            pool.difference_update(a)
            res=rec(ans+[a])
            if res:return res
            pool.update(a)
            if cap<=0:return
    return rec([])
if __name__=='__main__':
 import sys
 for p in map(int,sys.argv[1:]):
  for r in [1,3,9,13,15]:
   for h in range(p):
    for rad,S,U,g,rev in [(rad,S,U,g,rev) for rad in (1,2,3,4) for S in (0,-1,1,-2,2) for U in (0,-1,1,-2,2) for g in (0,1,-1) for rev in (0,1)]:
        rows,extra,opts=build(r,h,p,S,U,g,rev,rad,-8)
        if len(extra)>15: continue
        ans=solve(rows,extra,opts,500)
        if ans:
            print(r,h,p,S,U,g,rev,rad,'extra',pretty([extra]),'minus',pretty(set(rows)-set(ans)),'plus',pretty(set(ans)-set(rows)),flush=True);break
    else:print('fail',r,h,p,flush=True)
