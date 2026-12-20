# Independent audit (Opus): super edge-magic deficiency of Q4.
import itertools, json, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V=list(range(16))
E=[(u,u^(1<<b)) for u in V for b in range(4) if not u&(1<<b)]
assert len(E)==32 and all(sum(1 for e in E if v in e)==4 for v in V)

# 1. verify the labelling with the FULL definition (vertex+edge labels, constant valence)
d=json.load(open('../q4.json'))
f=d['vertices']; iso=d['isolates']; k=d['valence']; p=16+len(iso)
assert sorted(f+iso)==list(range(1,p+1))
g={e:k-f[e[0]]-f[e[1]] for e in E}
assert sorted(g.values())==list(range(p+1,p+33)), sorted(g.values())
# cross-check with file's edge labels
for b,row in enumerate(d['edges_by_step']):
    us=[u for u in V if not u&(1<<b)]
    for u,lab in zip(us,row): assert g[(u,u^(1<<b))]==lab
print("labelling of Q4 u 3K1 valid: p=%d, valence=%d, edge labels %d..%d"%(p,k,p+1,p+32))

# 2. SAT: exists injective f:V(Q4)->{1..p} with 32 edge sums distinct & consecutive [s,s+31]
# (superness: vertex labels exactly {1..p}; isolates absorb the unused ones, so injective into [1,p] suffices)
def feasible(dd):
    p=16+dd; res=[]
    for s in range(3, 2*p-1-31+1):
        pool=IDPool(); x=lambda v,l: pool.id(('x',v,l))
        cl=[]
        for v in V:
            cl+=CardEnc.equals([x(v,l) for l in range(1,p+1)],1,vpool=pool,encoding=EncType.seqcounter).clauses
        for l in range(1,p+1):
            cl+=CardEnc.atmost([x(v,l) for v in V],1,vpool=pool,encoding=EncType.seqcounter).clauses
        # y(e,t): edge e has sum t
        for e in E:
            u,v=e; ys=[]
            for t in range(s,s+32):
                y=pool.id(('y',e,t)); ys.append(y)
                # y -> OR_{a+b=t} (x(u,a)&x(v,b)) ; encode with z
                zs=[]
                for a in range(1,p+1):
                    b=t-a
                    if 1<=b<=p and a!=b:
                        z=pool.id(('z',e,a)); # z means x(u,a) & sum=t chosen -> x(v,t-a)
                        cl.append([-y,-x(u,a),x(v,b)])
                # if u has label a and v label b with a+b=t, y must be true
                for a in range(1,p+1):
                    b=t-a
                    if 1<=b<=p and a!=b: cl.append([-x(u,a),-x(v,b),y])
            # sum must lie in window
            cl.append(ys)
            cl+=CardEnc.atmost(ys,1,vpool=pool,encoding=EncType.pairwise).clauses
            # forbid sums outside window
            for a in range(1,p+1):
                for b in range(1,p+1):
                    if a!=b and not (s<=a+b<=s+31): cl.append([-x(u,a),-x(v,b)])
        for t in range(s,s+32):
            cl+=CardEnc.equals([pool.id(('y',e,t)) for e in E],1,vpool=pool,encoding=EncType.seqcounter).clauses
        S=Cadical153(bootstrap_with=cl); t0=time.time(); r=S.solve()
        lab=None
        if r:
            m=set(l for l in S.get_model() if l>0)
            lab=[next(l for l in range(1,p+1) if x(v,l) in m) for v in V]
            sums=sorted(lab[u]+lab[w] for u,w in E)
            assert sums==list(range(s,s+32)) and len(set(lab))==16
        res.append((s,r,round(time.time()-t0,2),lab)); S.delete()
    return res
for dd in range(0,5):
    p=16+dd
    print("d=%d p=%d windows s in [3,%d]:"%(dd,p,2*p-1-31), feasible(dd))
