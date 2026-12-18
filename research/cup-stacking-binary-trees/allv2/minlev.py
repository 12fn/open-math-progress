# SEARCH CODE (untrusted): for each weight w find a shave certificate (K) at the lowest level we can.
import sys, os, json, time, glob
import gen
def run(K,w0,w1,tl,span,workers):
    for w in range(w0,w1+1):
        if w-K-1<0: continue
        have=[int(f.split('_L')[1].split('.')[0]) for f in glob.glob(f"sc/s_w{w}_K{K}_L*.json")]
        L=K+1
        while (2**(K+1)-1)*2**(L-K) < w-K: L+=1
        top=min(L+span, min(have)-1 if have else 10**9, w)
        done=False
        while L<=top and not done:
            res='INFEASIBLE'
            for b0 in (0,1,2):
                if K+b0>L: continue
                t0=time.time(); r=gen.solve_game(w,K,L,b0=b0,tl=tl,workers=workers)
                if not isinstance(r,str):
                    json.dump(r,open(f"sc/s_w{w}_K{K}_L{r['Lmax']}.json",'w')); res=f"OK b0={b0} Lmax={r['Lmax']}"; done=True; break
                if r=='UNK': res='UNK'
            print(w,K,L,res,flush=True)
            L+=1
if __name__=="__main__":
    K,w0,w1=map(int,sys.argv[1:4]); tl=float(sys.argv[4]); span=int(sys.argv[5])
    run(K,w0,w1,tl,span,2)
