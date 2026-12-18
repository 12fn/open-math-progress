# SEARCH DRIVER (untrusted): for each weight, push the level of the K=3 band certificate down while the IP succeeds quickly.
import sys, json, time, gen, check
w0,w1=int(sys.argv[1]),int(sys.argv[2]); tl=float(sys.argv[3]); K=int(sys.argv[4]) if len(sys.argv)>4 else 3
D=check.load_all(False)
for w in range(w0,w1+1):
    L=D['lev'].get((w,K),w)-1
    while L>=K+1:
        ok=False
        for b0 in (1,2):
            if K+b0>L: continue
            r=gen.solve_game(w,K,L,b0=b0,tl=tl,workers=6)
            if not isinstance(r,str):
                json.dump(r,open(f"sc/s_w{w}_K{K}_L{r['Lmax']}.json",'w')); print(w,K,L,'OK',r['Lmax'],flush=True); L=r['Lmax']-1; ok=True; break
        if not ok: print(w,K,L,'stop',flush=True); break
