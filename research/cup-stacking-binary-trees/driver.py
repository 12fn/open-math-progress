import sys, json, os, time
from concurrent.futures import ProcessPoolExecutor
import game2
CONF=[dict(K=3,b0=1,tl=40),dict(K=3,b0=2,tl=90),dict(K=2,b0=1,tl=20),dict(K=2,b0=2,tl=40),dict(K=1,b0=1,tl=10),dict(K=1,b0=2,tl=10),dict(K=1,b0=3,tl=20),dict(K=2,b0=3,tl=60),dict(K=3,b0=3,tl=240,kmax=3)]
def work(h):
    t0=time.time()
    for cf in CONF:
        K=cf['K']
        if h-K-1<0 or h-K-1==2: continue
        fn=f"sched/K{K}_h{h}.json"
        if os.path.exists(fn): return (h,K,'cached')
        try: r=game2.solve_game(h,workers=4,**cf)
        except Exception as e: r='ERR '+repr(e)[:80]
        if not isinstance(r,str):
            json.dump(r,open(fn,"w")); return (h,K,f"OK b0={cf['b0']} {time.time()-t0:.0f}s")
    return (h,None,f"FAIL {time.time()-t0:.0f}s")
if __name__=="__main__":
    h0,h1=int(sys.argv[1]),int(sys.argv[2])
    with ProcessPoolExecutor(7) as ex:
        for res in ex.map(work,range(h0,h1+1)): print(*res,flush=True)
