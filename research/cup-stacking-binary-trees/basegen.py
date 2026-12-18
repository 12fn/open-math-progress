import sys, json, os, time
from concurrent.futures import ProcessPoolExecutor
import game2
os.makedirs("base",exist_ok=True)
def work(a):
    h,cap,mf=a
    fn=f"base/K3_h{h}_cap{cap}_mf{mf}.json"
    if os.path.exists(fn): return (h,cap,mf,'cached')
    t0=time.time()
    for b0,tl in ((1,30),(2,60),(3,120)):
        if 3+b0>=cap: continue
        try: r=game2.solve_game(h,3,b0=b0,tl=tl,workers=4,Lcap=cap,minfrac=(mf,100) if mf else None)
        except Exception as e: r='ERR '+repr(e)[:100]
        if not isinstance(r,str):
            json.dump(r,open(fn,"w")); return (h,cap,mf,f"OK b0={b0} {time.time()-t0:.0f}s")
    return (h,cap,mf,f"FAIL({r}) {time.time()-t0:.0f}s")
if __name__=="__main__":
    h0,h1=int(sys.argv[1]),int(sys.argv[2]); off=int(sys.argv[3]); mf=int(sys.argv[4])
    jobs=[(h,h//2-off,mf) for h in range(h0,h1+1)]
    with ProcessPoolExecutor(8) as ex:
        for res in ex.map(work,jobs): print(*res,flush=True)
