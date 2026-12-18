# helper (untrusted): which single missing direct certificate Z(m',l',c') with m' <= MM would unlock the most X(m,c) entries?
import sys, os, check
CM=int(sys.argv[1]); MM=int(sys.argv[2]); MTOP=int(sys.argv[3]) if len(sys.argv)>3 else 30
D=check.load_all(False)
def score(Z): return sum(1 for c in range(2,CM+1) for m in range(max(7,c-2),MTOP+1) if (m,1,c) in Z)
base=score(check.z_table(D,CM+8,mmax=MTOP))
res=[]
for m in range(0,MM+1):
    for l in range(0,check.LMAXT+1):
        for c in range(l+1,CM+8):
            if (m,l,c) in D['zdirect']: continue
            if os.path.exists(f"zc/z_m{m}_l{l}_c{c}.json.inf") or (l==1 and os.path.exists(f"xc/x_m{m}_c{c}.json.inf")): continue
            D['zdirect'][(m,l,c)]=[]
            s=score(check.z_table(D,CM+8,mmax=MTOP))
            del D['zdirect'][(m,l,c)]
            if s>base: res.append((s-base,m,l,c))
res.sort(reverse=True)
print('base',base)
for r in res[:40]: print(r)
