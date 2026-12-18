# helper (untrusted): which not-yet-found small instances would the optimistic table use for columns c0..c1?
import check, os, sys, blanket
c0,c1,MM=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
D=check.load_all(False)
added=set()
for m in range(0,MM+1):
    for l in range(0,7):
        for c in range(l+1,48):
            if (m,l,c) in D['zdirect']: continue
            fn=f"zc/z_m{m}_l{l}_c{c}.json"
            if os.path.exists(fn+'.inf') or (l==1 and os.path.exists(f"xc/x_m{m}_c{c}.json.inf")): continue
            if m<=4 and os.path.exists(fn+'.unk'): continue
            if not blanket.countable(m,l,c): continue
            D['zdirect'][(m,l,c)]=[]; added.add((m,l,c))
Z=check.z_table(D,48,mmax=60)
used={}
def trace(k,top):
    how=Z.get(k)
    if how is None: return
    m,l,c=k
    if how[0]=='direct':
        if k in added: used.setdefault(k,set()).add(top)
    elif how[0]=='shave': trace((m-how[1]-1,l,c),top)
    else:
        trace((m-1,l+1,c+1),top); trace((m-1,0,c+1),top)
for c in range(c0,c1+1):
    for m in range(max(7,c-2),50):
        l=check.export_run(Z,m,c)
        if l is None: print('still missing',m,c); continue
        trace((m,l,c),(m,c))
        for d in range(1,l): trace((m-d,0,c-d),(m,c))
for k,v in sorted(used.items(), key=lambda kv:-len(kv[1])): print(k,len(v))
