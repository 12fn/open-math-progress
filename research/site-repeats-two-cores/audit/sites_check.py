# The referee's program for two cores. Definitions from Baar et al. 2019, Sections II and III only. Needs networkx.
import itertools, random, math
import networkx as nx
def leaves(t): return [t] if isinstance(t,int) else leaves(t[0])+leaves(t[1])
def inner(t):  return [] if isinstance(t,int) else [t]+inner(t[0])+inner(t[1])
def load_literal(rows,t,block):            # literal partial sites
    return sum(len({tuple(rows[l][s] for l in leaves(q)) for s in block}) for q in inner(t))
def class_table(rows,ops,ns):              # ops: postorder list, ints=leaf, None=join ; returns per inner node a class id per site
    st=[];out=[]
    for o in ops:
        if o is None:
            b=st.pop();a=st.pop();ids={};c=[ids.setdefault((a[s],b[s]),len(ids)) for s in range(ns)]
            out.append(tuple(c));st.append(c)
        else: st.append(rows[o])
    assert len(st)==1
    return out
def ops_of(t):
    return [t] if isinstance(t,int) else ops_of(t[0])+ops_of(t[1])+[None]
from collections import Counter
def loads(tab,block): return sum(m*len({c[s] for s in block}) for c,m in tab)
def two_core_opt(tab,ns,allow_empty=True):
    best=None;arg=[]
    for mask in range(1<<(ns-1)):          # site ns-1 fixed in block 2
        A=[i for i in range(ns) if mask>>i&1];B=[i for i in range(ns) if not mask>>i&1]
        if not A and not allow_empty: continue
        v=max(loads(tab,A) if A else 0,loads(tab,B))
        if best is None or v<best: best=v;arg=[mask]
        elif v==best: arg.append(mask)
    return best,arg
def bis(G):
    n=G.number_of_nodes()
    return min(sum((u in S)!=(v in S) for u,v in G.edges) for S in map(set,itertools.combinations(range(n),n//2)))
def reduction(G):
    n=G.number_of_nodes();b=math.ceil(math.log2(n));R=n*(b-1)+1;h=n//2
    rows=[''.join('AC'[v>>j&1] for v in range(n)) for j in range(b)]
    ops=[0]
    for j in range(1,b): ops+=[j,None]
    tests=[set(e) for e in G.edges]*2+[{v} for v in range(n) for _ in range(n-G.degree(v))]
    assert len(tests)==n*n
    for _ in range(R):
        for T in tests:
            i=len(rows);rows.append(''.join('C' if v in T else 'A' for v in range(n)));rows.append('A'*n)
            ops+=[i,i+1,None,None]
    M=n*n*(h+1)+n*h
    return rows,ops,(lambda k:R*(M+k+1)-1),R,M
if __name__=='__main__':
    # Figure 1 of the paper, columns 1,2,5,3,4 (the rows are listed in another order; the third tree is the one in the figure)
    rows=['AAAGG','CTTCG','GCCAG','GGGCC']
    for t in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)),(((0,1),2),3),(((1,2),0),3),(((0,1),3),2)]:
        print('fig1',t,load_literal(rows,t,[0,1,2]),load_literal(rows,t,[3,4]))
    random.seed(1)
    # literal loads == table loads == hypergraph loads on random targets
    def rt(l):
        if len(l)==1: return l[0]
        k=random.randint(1,len(l)-1);return (rt(l[:k]),rt(l[k:]))
    for _ in range(400):
        m=random.randint(2,7);ns=random.randint(2,7);al='ACGT-'[:random.randint(2,5)]
        rows=[''.join(random.choice(al) for _ in range(ns)) for _ in range(m)];l=list(range(m));random.shuffle(l);t=rt(l)
        tab=Counter(class_table(rows,ops_of(t),ns)).items()
        edges=[]
        for q in inner(t):
            d={}
            for s in range(ns): d.setdefault(tuple(rows[x][s] for x in leaves(q)),set()).add(s)
            edges+=list(d.values())
        for mask in range(1,1<<ns):
            B=[s for s in range(ns) if mask>>s&1]
            assert load_literal(rows,t,B)==loads(tab,B)==sum(bool(e&set(B)) for e in edges)
    print('400 random targets: literal = table = hypergraph')
    cnt=Counter();thr=0
    Gs=[nx.empty_graph(6),nx.complete_graph(6),nx.complete_bipartite_graph(3,3),nx.star_graph(5),nx.disjoint_union(nx.complete_graph(3),nx.complete_graph(3)),nx.disjoint_union(nx.complete_graph(4),nx.empty_graph(2)),nx.disjoint_union(nx.complete_graph(5),nx.empty_graph(3)),nx.cycle_graph(8),nx.hypercube_graph(3),nx.star_graph(7),nx.complete_graph(8)]
    Gs+=[nx.gnp_random_graph(random.choice([6,6,8,8,10]),random.random(),seed=i) for i in range(60)]
    for G in Gs:
        G=nx.convert_node_labels_to_integers(G);n=G.number_of_nodes()
        rows,ops,L,R,M=reduction(G);tab=list(Counter(class_table(rows,ops,n)).items())
        opt,arg=two_core_opt(tab,n);k0=bis(G)
        for k in range(0,n*n//4+1):
            assert (opt<=L(k))==(k0<=k),(n,k,k0,opt); thr+=1
        for a in arg: assert bin(a).count('1')==n//2
        # exact formula incl. unbalanced blocks
        for s in range(3,n+1):
            B=random.sample(range(n),s);c=sum((u in B)!=(v in B) for u,v in G.edges)
            d=loads(tab,B)-R*(n*n*(s+1)+n*s+c); assert 0<=d<=R-1
        cnt[n]+=1
    print('graphs by n',dict(cnt),'thresholds',thr,'rows n=6:',len(reduction(nx.path_graph(6))[0]))
