# SEARCH CODE (untrusted): targeted shave certificates: args tl K w:L ...  (tries b0 = 1,2,0,3 with the level cap L)
import sys, json, time, gen
tl=float(sys.argv[1]); K=int(sys.argv[2])
for spec in sys.argv[3:]:
    w,L=map(int,spec.split(':'))
    res='INFEASIBLE'
    for b0 in (1,2,0,3):
        if K+b0>L: continue
        t0=time.time(); r=gen.solve_game(w,K,L,b0=b0,tl=tl,workers=int(__import__("os").environ.get("XW","2")))
        if not isinstance(r,str):
            json.dump(r,open(f"sc/s_w{w}_K{K}_L{r['Lmax']}.json",'w')); res=f"OK b0={b0} Lmax={r['Lmax']} {time.time()-t0:.0f}s"; break
        if r=='UNK': res='UNK'
    print(w,K,L,res,flush=True)
