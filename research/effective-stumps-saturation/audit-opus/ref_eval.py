"""Referee: evaluate every order list in orders.txt / small.json from the raw definition.
Both polarities at each cut between different labels, dedupe, full inclusion pruning.
No import from the author's files. Compared with the closed formulas as I read them in proof.md."""
import json,sys
from math import comb
AL="0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
def minimal(m,p,orders):
    X=(1<<m)-1; err=set()
    for o in orders:
        assert len(o)==m and set(o)==set(range(m))
        for k in range(1,m):
            if (o[k-1]<p)==(o[k]<p): continue
            pred=sum(1<<v for v in o[:k])      # predicted positive on the prefix
            e=pred^((1<<p)-1)
            err.add(e); err.add(X^e)
    by={}
    for e in err: by.setdefault(bin(e).count('1'),[]).append(e)
    sizes=sorted(by); keep=[]
    if len(err)<6000:
        for s in sizes:
            low=[e for t in sizes if t<s for e in by[t]]
            keep+= [e for e in by[s] if not any(f&e==f for f in low)]
        return keep
    # big systems: decide domination by walking down one point at a time through ALL subsets seen,
    # which is enough when the lower occupied sizes are s-1 or s-2
    for s in sizes:
        for e in by[s]:
            pts=[i for i in range(m) if e>>i&1]; dom=False
            for i in pts:
                if e^(1<<i) in err: dom=True;break
            if not dom:
                for a in range(len(pts)):
                    for b in range(a):
                        if e^(1<<pts[a])^(1<<pts[b]) in err: dom=True;break
                    if dom:break
            if not dom:
                assert all(t>=s-2 for t in sizes if t<s), "need deeper search"
                keep.append(e)
    return keep
def r(c):
    k=2
    while k*(k-1)//2<c:k+=1
    return k
def W(n,j): return comb(n,j//2)*comb(n+1,(j+1)//2)
def V(n,i): return comb(n,i)*comb(n,i+1)
def f11(n,d):
    b=n-2
    return (2*n-2)*d+max([min(2*d,n+1)]+[c+min(2*(d-c),n-r(c)) for c in range(1,min(b,d)+1)])
if __name__=="__main__":
    base=sys.argv[1]; tot={}; bad=0
    for line in open(base+"/orders.txt"):
        kind,n,*w=line.split(); n=int(n); O=[[AL.index(c) for c in x] for x in w]; d=len(O)
        m=2*n if kind in("even","sparse") else 2*n+1
        got=len(minimal(m,n,O))
        want={"odd":comb(m,n)-1,"even":comb(m,n-1) if n else 0,"rank":sum(min(2*d,W(n,j)) for j in range(1,n+1)),
              "sparse":(m-1)*d,"mixed":f11(n,d) if n>=8 else None}[kind]
        if kind=="odd": assert 2*d==comb(n,n//2)*comb(n+1,(n+1)//2)==max(W(n,j) for j in range(1,n+1)),(n,d)
        if kind=="even": assert d==max(V(n,i) for i in range(n))==comb(n,(n-1)//2)*comb(n,(n+1)//2)
        if got!=want: bad+=1; print("BAD",kind,n,d,got,want)
        t=tot.setdefault(kind,[0,set()]); t[0]+=1; t[1].add((n,d))
    print({k:v[0] for k,v in tot.items()},"mismatches",bad)
    print("mixed ranges per n:",{n:(min(d for a,d in tot["mixed"][1] if a==n),max(d for a,d in tot["mixed"][1] if a==n),2*n-2-r(n-2)) for n in sorted({a for a,_ in tot["mixed"][1]})})
    S=json.load(open(base+"/small.json"))
    print("small.json:",{m:[len(minimal(int(m),p,O)) for q,p,O in v.values()] for m,v in S.items()}, "feature counts ok", all(len(O)<=int(d) for v in S.values() for d,(q,p,O) in v.items()))
    print("17,8 ->",f11(8,8)," level-only ->",sum(min(16,W(8,j)) for j in range(1,9)))
