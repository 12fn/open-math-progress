# SEARCH CODE (untrusted): direct CP-SAT search for export certificates Z(m, l, c).
# Host: infinite heap, sink = vertex 1, g = 2^c, tail = 2^(c-1), ..., 2^(c-l) (l vertices above g), T_m = subtree below g.
# Z(m,l,c): all cups of tail u T_m can be brought to the sink.   X(m,c) = Z(m,1,c).
import sys, json, os, time
from xs import solve_sink, subtree
def zverts(m,l,c):
    return [2**(c-i) for i in range(1,l+1)]+subtree(2**c,m)
def attempt(m,l,c,tl):
    fn=f"zc/z_m{m}_l{l}_c{c}.json"
    if os.path.exists(fn): return 'cached'
    if os.path.exists(fn+'.inf'): return 'INF(cached)'
    if os.path.exists(fn+'.unk') and float(open(fn+'.unk').read())>=tl: return 'UNK(cached)'
    if l==1 and os.path.exists(f"xc/x_m{m}_c{c}.json"): return 'cached(x)'
    mv=solve_sink(zverts(m,l,c),1,tl=tl)
    if mv is None:
        open(fn+'.inf','w').write('infeasible per CP-SAT (search information only, not a certificate)\n'); return 'INF'
    if mv=='UNK':
        open(fn+'.unk','w').write(str(tl)); return 'UNK'
    json.dump({'m':m,'l':l,'c':c,'moves':[list(a) for a in mv]},open(fn,'w'))
    return 'OK'
if __name__=="__main__":
    tl=float(sys.argv[1])
    for spec in sys.argv[2:]:
        ms,ls,cs=spec.split(':')
        rng=lambda s: range(int(s.split('-')[0]),int(s.split('-')[-1])+1)
        for c in rng(cs):
            for m in rng(ms):
                for l in rng(ls):
                    if c<l+1: continue
                    t0=time.time(); print(m,l,c,attempt(m,l,c,tl),f"{time.time()-t0:.0f}s",flush=True)
