# The referee's program for the extension to every fixed c>=3 (here c=3), via G + one heavy clique of size h; and the variant that does not count the top root.
import itertools, random, math
import networkx as nx
from collections import Counter
from sites_check import class_table, loads, bis, two_core_opt, reduction
def red3(G,k):
    n0=G.number_of_nodes();h=n0//2;n=3*h;W=k+1
    w=Counter({tuple(sorted(e)):1 for e in G.edges});w.update({(n0+i,n0+j):W for i,j in itertools.combinations(range(h),2)})
    deg=Counter()
    for (u,v),m in w.items(): deg[u]+=m;deg[v]+=m
    N=max(max(deg.values(),default=0),1);b=math.ceil(math.log2(n));R=n*(b-1)+1
    rows=[''.join('AC'[v>>j&1] for v in range(n)) for j in range(b)];ops=[0]
    for j in range(1,b): ops+=[j,None]
    tests=[]
    for e,m in w.items(): tests+=[set(e)]*(2*m)
    for v in range(n): tests+=[{v}]*(N-deg[v])
    L=len(tests)
    for T in tests*R:
        i=len(rows);rows+=[''.join('C' if v in T else 'A' for v in range(n)),'A'*n];ops+=[i,i+1,None,None]
    return rows,ops,R*(L*(h+1)+N*h+k+1)-1,n,h
random.seed(3);res=Counter()
for i in range(14):
    G=nx.gnp_random_graph(6,random.uniform(.2,.95),seed=100+i);k0=bis(G)
    for k in (k0-1,k0,k0+1):
        if k<0: continue
        rows,ops,th,n,h=red3(G,k);tab=list(Counter(class_table(rows,ops,n)).items());memo={}
        def f(B):
            if B not in memo: memo[B]=loads(tab,B) if B else 0
            return memo[B]
        ok=False
        for a in itertools.product(range(3),repeat=n-1):
            a=(0,)+a
            if all(f(tuple(s for s in range(n) if a[s]==c))<=th for c in range(3)): ok=True;break
        assert ok==(k0<=k),(i,k,k0);res[ok]+=1
print('c=3 instances',dict(res))
for i in range(10):
    G=nx.gnp_random_graph(6,.5,seed=i);rows,ops,Lk,R,M=reduction(G);t=class_table(rows,ops,6)[:-1]
    opt,_=two_core_opt(list(Counter(t).items()),6)
    for k in range(10): assert (opt<=Lk(k)-3)==(bis(G)<=k)
print('top root not counted, threshold shifted by h: ok')
