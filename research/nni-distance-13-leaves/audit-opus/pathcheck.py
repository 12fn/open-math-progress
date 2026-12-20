# Independent path check: explicit NNI neighbour generation on unrooted trees.
import sys, ast, itertools
def parse(s): return ast.literal_eval(s)
def to_adj(t):
    adj={}; cnt=[100]
    def add(a,b): adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    def rec(v):
        if isinstance(v,int): return v
        a,b=rec(v[0]),rec(v[1]); n=cnt[0]; cnt[0]+=1; add(n,a); add(n,b); return n
    r=rec(t); add(0,r); return adj
def splits(adj):
    leaves=frozenset(v for v in adj if v<100); out=set()
    for u in adj:
        for w in adj[u]:
            if u>=100 and w>=100:
                # side containing w after removing edge u-w
                seen={u,w}; st=[w]; side=set()
                while st:
                    x=st.pop()
                    if x<100: side.add(x)
                    for y in adj[x]:
                        if y not in seen: seen.add(y); st.append(y)
                s=frozenset(side); out.add(min(s,leaves-s,key=lambda z:(0 in z)))
    return frozenset(out)
def nni_neighbours(adj):
    res=set()
    for u in list(adj):
        for w in list(adj[u]):
            if u>=100 and w>=100 and u<w:
                A,B=[x for x in adj[u] if x!=w]; C,D=[x for x in adj[w] if x!=u]
                for (x,y) in ((B,C),(B,D)):  # swap B with C, or B with D
                    n={k:set(v) for k,v in adj.items()}
                    n[u].remove(x); n[x].remove(u); n[w].remove(y); n[y].remove(w)
                    n[u].add(y); n[y].add(u); n[w].add(x); n[x].add(w)
                    res.add(splits(n))
    return res
rows=[parse(l) for l in open(sys.argv[1]).read().split()]
for t in rows:
    lv=[];  
    def L(v):
        if isinstance(v,int): lv.append(v)
        else: L(v[0]); L(v[1])
    L(t); assert sorted(lv)==list(range(1,13)), lv
    assert len(splits(to_adj(t)))==10
ok=True
for i in range(len(rows)-1):
    a=to_adj(rows[i]); b=splits(to_adj(rows[i+1]))
    nb=nni_neighbours(a)
    assert len(nb)==20, len(nb)
    if b not in nb: print("STEP",i,"NOT NNI"); ok=False
print("steps",len(rows)-1,"all valid NNI" if ok else "INVALID")
print("endpoints distinct splits:", len(splits(to_adj(rows[0]))&splits(to_adj(rows[-1]))),"shared splits")
