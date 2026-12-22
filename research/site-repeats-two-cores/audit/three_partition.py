# The auditor's program for Theorem 3 (number of cores in the input), two cores and six numbers.
import itertools,random
from math import ceil,log2
def build(sizes,B,m):
    n=len(sizes);b=max(1,ceil(log2(n)));L=sum(sizes);R=n*b+1
    nodes=[]  # each inner node: tuple of class labels per site
    rows=[tuple(v>>i&1 for v in range(n)) for i in range(b)]
    cur=[rows[0]]
    for r in rows[1:]:
        cur.append(r);nodes.append(tuple(zip(*cur)))
    code=len(nodes)
    for _ in range(R):
        for i,s in enumerate(sizes):
            for _ in range(s):
                c1=tuple(int(v==i) for v in range(n));c0=(0,)*n
                nodes.append(tuple(zip(c1,c0)))      # cherry
                cur+= [c1,c0]
                nodes.append(tuple(range(n)))        # root path: code part already separates every site
    assert len(set(zip(*rows)))==n
    return nodes,R*(3*L+L+B)+R-1
def load(nodes,bl):return sum(len({nd[v] for v in bl}) for nd in nodes)
def three(sizes,B):
    n=len(sizes)
    return any(sum(sizes[i] for i in T)==B for T in itertools.combinations(range(n),3))  # m=2
random.seed(5);res=[]
want=[True]*12+[False]*12
while want:
    B=random.randint(14,40);s=[random.randint(B//4+1,(B-1)//2) for _ in range(6)]
    if sum(s)!=2*B or not all(B/4<x<B/2 for x in s):continue
    if three(s,B)!=want[0]:continue
    want.pop(0)
    nodes,T=build(s,B,2);memo={}
    cnt={}
    for nd in nodes:
        k={}
        t=tuple(k.setdefault(x,len(k)) for x in nd);cnt[t]=cnt.get(t,0)+1
    f=lambda bl:sum(w*len({nd[v] for v in bl}) for nd,w in cnt.items())
    ok=any(max(f([v for v in range(6) if a>>v&1]),f([v for v in range(6) if not a>>v&1]))<=T for a in range(1,63))
    res.append((ok,three(s,B)));assert ok==three(s,B),(s,B)
print(len(res),'agree; yes:',sum(a for a,_ in res))
