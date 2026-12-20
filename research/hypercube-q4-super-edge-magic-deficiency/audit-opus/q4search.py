# Independent exhaustive search (Opus): does Q4 + d isolates admit a super edge-magic labelling?
# Equivalent condition: injective f:V(Q4)->{1..p}, p=16+d, with the 32 edge sums f(u)+f(v) = s..s+31.
# Search over target sums in increasing order; each target t must be realised by exactly one edge.
import sys, json, time
sys.setrecursionlimit(10000)
V=range(16)
ADJ=[[u^(1<<b) for b in range(4)] for u in V]
E=[(u,u^(1<<b)) for u in V for b in range(4) if not u&(1<<b)]
def verify_full(f, iso, k):
    p=16+len(iso)
    assert sorted(list(f)+list(iso))==list(range(1,p+1))
    g=[k-f[u]-f[v] for u,v in E]
    assert sorted(g)==list(range(p+1,p+33))
    return True
d0=json.load(open('../q4.json')); verify_full(d0['vertices'],d0['isolates'],d0['valence'])
print("given labelling: full-definition check OK (vertex labels 1..19, edge labels 20..51, k=55)")

def search(p, s, want_all=False):
    lab=[0]*16; vert={}  # label->vertex
    used=set()  # sums used
    nodes=[0]; found=[]
    hi=s+31
    def place(v,a):
        # assign label a to vertex v; check new edge sums
        new=[]
        for u in ADJ[v]:
            if lab[u]:
                t=lab[u]+a
                if t<s or t>hi or t in used or t in new: return None
                new.append(t)
        lab[v]=a; vert[a]=v; used.update(new); return new
    def unplace(v,a,new):
        lab[v]=0; del vert[a]; used.difference_update(new)
    def rec(t):
        nodes[0]+=1
        while t<=hi and t in used: t+=1
        if t>hi:
            if all(lab): found.append(list(lab)); return not want_all
            return False  # cannot happen: 32 sums used means all 32 edges labelled
        # realise sum t by labels a<b, a+b=t
        for a in range(max(1,t-p),(t+1)//2):
            b=t-a
            if b==a or b>p: continue
            va=vert.get(a); vb=vert.get(b)
            if va is not None and vb is not None: continue  # then edge (if any) already gave t or not adjacent
            if va is not None:
                for v in ADJ[va]:
                    if lab[v]==0:
                        nw=place(v,b)
                        if nw is not None:
                            if rec(t+1): return True
                            unplace(v,b,nw)
            elif vb is not None:
                for v in ADJ[vb]:
                    if lab[v]==0:
                        nw=place(v,a)
                        if nw is not None:
                            if rec(t+1): return True
                            unplace(v,a,nw)
            else:
                # both new: by arc-transitivity of Q4, WLOG the FIRST such edge ever is (0,1) with a at 0
                cand=[(0,1)] if not vert else [(x,y) for x in V for y in ADJ[x] if lab[x]==0 and lab[y]==0]
                for x,y in cand:
                    n1=place(x,a)
                    if n1 is None: continue
                    n2=place(y,b)
                    if n2 is not None:
                        if rec(t+1): return True
                        unplace(y,b,n2)
                    unplace(x,a,n1)
        return False
    rec(s)
    return found, nodes[0]
for d in range(0,4):
    p=16+d
    for s in range(3, 2*p-32+1):
        t0=time.time(); f,n=search(p,s)
        if f:
            lab=f[0]; iso=sorted(set(range(1,p+1))-set(lab)); k=p+33+s+31-(s+31)  # placeholder
            k=s+(p+32)  # smallest sum gets largest edge label: k = s + p+32
            verify_full(lab,iso,k)
            print(f"d={d} p={p} s={s}: FOUND {lab} isolates {iso} valence {k}  nodes={n} {time.time()-t0:.2f}s")
        else:
            print(f"d={d} p={p} s={s}: NONE (exhaustive) nodes={n} {time.time()-t0:.2f}s")
    if 2*p-32<3: print(f"d={d} p={p}: max sum {2*p-1} -> only {2*p-3} sums available in [3,{2*p-1}] < 32, impossible")
