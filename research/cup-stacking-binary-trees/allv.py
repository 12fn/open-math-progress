# All-vertex solvability for small h: direct CP-SAT, else decomposition (solve T_k around the target, export the rest to the target as a sink).
import sys, json, os, time
from cs import solve, subtree, replay, depth
os.makedirs("certs_allv",exist_ok=True)
def emb(x,v):
    d=depth(x); return (v<<d)+(x-(1<<d))
def get(h,t):
    fn=f"certs_allv/h{h}_t{t}.json"
    if os.path.exists(fn): return json.load(open(fn))['moves']
    return None
def attempt(h,t,tl):
    if get(h,t) is not None: return 'cached'
    n=2**(h+1)-1; r=2**t; V=subtree(1,h)
    mv=None; how=None
    if h<=5:
        mv=solve(V,{r:n},None,tl=tl); how='direct'
        if not isinstance(mv,list): mv=None
    if mv is None:
        for k in (5,4,6,3):
            if k>=h or t<h-k: continue
            sub=get(k,t-(h-k))
            if sub is None: continue
            a=2**(h-k)
            inner=set(subtree(a,k)); rest=[v for v in V if v not in inner]
            m2=solve(rest,{r:len(rest)},None,tl=tl)
            if isinstance(m2,list):
                mv=[(emb(x,a),emb(y,a)) for x,y in sub]+[tuple(m) for m in m2]; how=f'T_{k} at ancestor + export rest'; break
    if mv is None and h>5:
        mv=solve(V,{r:n},None,tl=tl); how='direct'
        if not isinstance(mv,list): mv=None
    if mv is None: return 'FAIL'
    fin=replay(set(V),mv); assert fin=={r:n}, fin
    json.dump({'h':h,'t':t,'how':how,'moves':[list(m) for m in mv]},open(f"certs_allv/h{h}_t{t}.json","w"))
    return how
if __name__=="__main__":
    tl=float(sys.argv[1])
    for h in map(int,sys.argv[2:]):
        for t in range(h+1):
            t0=time.time(); print(h,t,attempt(h,t,tl),f"{time.time()-t0:.0f}s",flush=True)
