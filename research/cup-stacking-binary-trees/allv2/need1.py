# helper (untrusted): smallest sets of not-yet-found small instances that would give G(m, c)
import check, os, sys, blanket, itertools
m0,c0,MM=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
D=check.load_all(False)
cand=[]
for m in range(0,MM+1):
    for l in range(0,7):
        for c in range(l+1,48):
            if (m,l,c) in D['zdirect']: continue
            fn=f"zc/z_m{m}_l{l}_c{c}.json"
            if os.path.exists(fn+'.inf') or (l==1 and os.path.exists(f"xc/x_m{m}_c{c}.json.inf")): continue
            if os.path.exists(fn+".unk") and (m<=4 or float(open(fn+".unk").read())>=500): continue
            if not blanket.countable(m,l,c): continue
            cand.append((m,l,c))
for k in cand: D['zdirect'][k]=[]
Z=check.z_table(D,48,mmax=60)
# relevant candidates: those reachable in derivations (over-approximation: same-column closure)
def ok(S):
    for k in cand:
        if k in S: D['zdirect'][k]=[]
        else: D['zdirect'].pop(k,None)
    Z=check.z_table(D,c0+12,mmax=m0+2)
    return check.export_run(Z,m0,c0) is not None
print('all:',ok(set(cand)))
# greedy minimisation
S=set(cand)
for k in sorted(cand, key=lambda k:(-k[0],-k[2],k[1])):
    if ok(S-{k}): S.discard(k)
print(sorted(S))
