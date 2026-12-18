# SEARCH DRIVER (untrusted): repeatedly pick the missing direct certificate Z(m',l',c') (m' <= MM) that would unlock most
# entries of the export table for c <= CM, and try to find it by CP-SAT (zs.py).
import sys, os, time, check, zs
CM=int(sys.argv[1]); MM=int(sys.argv[2]); tl=float(sys.argv[3]); budget=float(sys.argv[4]); MTOP=34
t_end=time.time()+budget
def score(D):
    Z=check.z_table(D,CM+8,mmax=MTOP)
    return sum(1 for c in range(2,CM+1) for m in range(max(7,c-2),MTOP+1) if check.export_run(Z,m,c) is not None)
tried=set()
while time.time()<t_end:
    D=check.load_all(False); base=score(D); res=[]
    for m in range(0,MM+1):
        for l in range(0,check.LMAXT+1):
            for c in range(l+1,CM+8):
                if (m,l,c) in D['zdirect'] or (m,l,c) in tried: continue
                fn=f"zc/z_m{m}_l{l}_c{c}.json"
                if os.path.exists(fn+'.inf') or (l==1 and os.path.exists(f"xc/x_m{m}_c{c}.json.inf")): continue
                if os.path.exists(fn+'.unk') and float(open(fn+'.unk').read())>=tl*6: continue
                # cheap counting filter: total cups must be a sum of admissible final sizes
                D['zdirect'][(m,l,c)]=[]
                s=score(D)
                del D['zdirect'][(m,l,c)]
                if s>base: res.append((s-base,-m,m,l,c))
    if not res: print('nothing left to try; base',base,flush=True); break
    res.sort(reverse=True)
    g,_,m,l,c=res[0]; tried.add((m,l,c))
    t0=time.time(); r=zs.attempt(m,l,c,tl)
    print('base',base,'try',(m,l,c),'gain',g,r,f"{time.time()-t0:.0f}s",flush=True)
