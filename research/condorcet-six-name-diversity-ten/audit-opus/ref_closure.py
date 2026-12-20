import itertools
def load(p): return [tuple(int(c) for c in l.strip()) for l in open(p) if l.strip()]
D=load('../cert/orders.txt'); C=load('../cert/core.txt'); n=10
print("core subset of full:", set(C)<=set(D))
pos=[{a:i for i,a in enumerate(r)} for r in D]
R={}
for T in itertools.combinations(range(n),3):
    R[T]=set(tuple(sorted(T,key=lambda a:ps[a])) for ps in pos)
# each 4-set is exactly a never-condition set?
for T,s in R.items():
    ok=[(x,k) for x in T for k in range(3) if all(r[k]!=x for r in s)]
    assert len(s)==4 and len(ok)>=1
# closure: all perms whose every triple restriction lies in R[T]; build by inserting names 0..9
def ok(p,new):
    for a,b in itertools.combinations([x for x in p if x!=new],2):
        T=tuple(sorted((a,b,new))); r=tuple(x for x in p if x in T)
        if r not in R[T]: return False
    return True
cur=[()]
for v in range(n):
    nxt=[]
    for p in cur:
        for i in range(len(p)+1):
            q=p[:i]+(v,)+p[i:]
            if ok(q,v): nxt.append(q)
    cur=nxt
print("closure size",len(cur),"equals witness:",set(cur)==set(D))
