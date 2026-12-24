# Referee check of the proof notes, written from the notes and from the paper of Bansal, Dong and Fernandez-Baca only. Needs numpy.
import itertools, random, sys
import numpy as np
random.seed(13)
# ---- trees: nested tuples, leaves are hashable non-tuple objects wrapped as ('L',x)
def leaf(x): return ('L',x)
def isleaf(t): return t[0]=='L'
def rand_binary(ts):
    ts=list(ts)
    while len(ts)>1:
        random.shuffle(ts); a=ts.pop(); b=ts.pop(); ts.append(('N',a,b))
    return ts[0]
def leaves(t):
    out=[];st=[t]
    while st:
        s=st.pop()
        if isleaf(s): out.append(s[1])
        else: st.extend(s[1:])
    return out
def graph(t):
    """adjacency (undirected) , leaf node ids, root id, depth"""
    adj=[];dep=[];lf={}
    def new(d): adj.append([]);dep.append(d);return len(adj)-1
    st=[(t,-1,0)];root=0
    while st:
        s,p,d=st.pop();v=new(d)
        if p>=0: adj[v].append(p);adj[p].append(v)
        if isleaf(s): lf[s[1]]=v
        else:
            for c in s[1:]: st.append((c,v,d+1))
    return adj,lf,root,dep
def distmat(adj,lf,order):
    """path lengths between leaves by BFS from each leaf"""
    n=len(order);idx=[lf[x] for x in order];M=np.zeros((n,n),dtype=np.int32)
    for i,x in enumerate(order):
        D=[-1]*len(adj);D[lf[x]]=0;q=[lf[x]]
        for v in q:
            for w in adj[v]:
                if D[w]<0: D[w]=D[v]+1;q.append(w)
        M[i]=[D[j] for j in idx]
    return M
def lcadepth(t,order):
    adj,lf,r,dep=graph(t);D=distmat(adj,lf,order);d=np.array([dep[lf[x]] for x in order])
    return (d[:,None]+d[None,:]-D)//2
def triples(n):
    a=np.array(list(itertools.combinations(range(n),3)),dtype=np.int32);return a[:,0],a[:,1],a[:,2]
def ttop(t,order,T):
    H=lcadepth(t,order);a,b,c=T
    x=np.stack([H[a,b],H[a,c],H[b,c]]);m=x.max(0);k=(x==m).sum(0)
    assert ((k==1)|(k==3)).all()
    return np.where(k==1,x.argmax(0),3).astype(np.int8)
def quads(n):
    c=np.fromiter(itertools.chain.from_iterable(itertools.combinations(range(n),4)),dtype=np.int16)
    return c.reshape(-1,4).T.astype(np.int32)
def qtop(adj,lf,order,Q):
    D=distmat(adj,lf,order);a,b,c,d=Q
    x=np.stack([D[a,b]+D[c,d],D[a,c]+D[b,d],D[a,d]+D[b,c]]);m=x.min(0);k=(x==m).sum(0)
    assert ((k==1)|(k==3)).all()
    return np.where(k==1,x.argmin(0),3).astype(np.int8)
def rooted_all(labs):
    """all rooted binary trees on a list of subtrees"""
    if len(labs)==1: return [labs[0]]
    out=[];f=labs[0];rest=labs[1:]
    for mask in range(2**len(rest)-1):
        L=[f]+[r for i,r in enumerate(rest) if mask>>i&1];R=[r for i,r in enumerate(rest) if not mask>>i&1]
        for x in rooted_all(L):
            for y in rooted_all(R): out.append(('N',x,y))
    return out
# ---- unrooted: refine one vertex of an adjacency list in every way, by inserting branches in edges
def unrooted_all(k):
    """all unrooted binary trees with leaves 0..k-1, as edge lists; internal nodes >=k"""
    cur=[[(0,k),(1,k),(2,k)]]
    for l in range(3,k):
        nxt=[];new=k+l-2
        for E in cur:
            for i,(u,v) in enumerate(E):
                nxt.append(E[:i]+E[i+1:]+[(u,new),(new,v),(l,new)])
        cur=nxt
    return cur
def refine_vertex(adj,v):
    nb=adj[v];k=len(nb)
    for E in unrooted_all(k):
        A=[list(a) for a in adj];A[v]=[]
        for w in nb: A[w]=[z for z in A[w] if z!=v]
        base=len(A);ids={}
        def nid(u):
            if u<k: return nb[u]
            if u not in ids: ids[u]=len(A);A.append([])
            return ids[u]
        for u,w in E:
            x,y=nid(u),nid(w);A[x].append(y);A[y].append(x)
        yield A
def suppress(adj,v):
    a,b=adj[v];A=[list(x) for x in adj];A[v]=[]
    A[a]=[b if z==v else z for z in A[a]];A[b]=[a if z==v else z for z in A[b]];return A
# ---- the construction
def pgl(p):
    INF=p;S=set()
    def f(a,b,c,d,x):
        n,m=(a,c) if x==INF else ((a*x+b)%p,(c*x+d)%p)
        return INF if m==0 else n*pow(m,-1,p)%p
    for a,b,c,d in itertools.product(range(p),repeat=4):
        if (a*d-b*c)%p: S.add(tuple(f(a,b,c,d,x) for x in range(p+1)))
    S=sorted(S);assert len(S)==(p+1)*p*(p-1);return S
def construct(p,arcs,seedtrees=True):
    G=pgl(p);random.shuffle(G);z=random.randrange(p+1);labs=[x for x in range(p+1) if x!=z]
    random.shuffle(labs)                                    # vertex v -> label labs[v]
    pos=rand_binary([('N',('N',leaf(0),leaf(1)),leaf(2))]+[leaf(i) for i in range(3,p+1)])
    def cp(t,i,g): return leaf((i,g[t[1]])) if isleaf(t) else ('N',)+tuple(cp(s,i,g) for s in t[1:])
    want={(z,labs[u],labs[v]) for u,v in arcs};assert len(want)==len(arcs)
    ent0=[];ent=[];used=0
    for i,g in enumerate(G):
        t=cp(pos,i,g);ent0.append(t)
        if g[:3] in want:
            used+=1
            old=('N',('N',leaf((i,g[0])),leaf((i,g[1]))),leaf((i,g[2])));nw=('N',('N',leaf((i,g[0])),leaf((i,g[2]))),leaf((i,g[1])))
            def rep(s): return nw if s==old else (s if isleaf(s) else ('N',)+tuple(rep(c) for c in s[1:]))
            t2=rep(t);assert t2!=t;t=t2
        ent.append(t)
    assert used==len(arcs)
    perm=list(range(len(G)));random.shuffle(perm)
    shape=rand_binary([leaf(i) for i in perm])
    def fill(s,E): return E[s[1]] if isleaf(s) else ('N',fill(s[1],E),fill(s[2],E))
    A0=fill(shape,ent0);A=fill(shape,ent)
    groups=[rand_binary([leaf((i,x)) for i in range(len(G))]) for x in range(p+1)]
    return A0,A,groups,len(G),z,labs
def fas(n,arcs):
    return min(sum(pi[u]>pi[v] for u,v in arcs) for pi in itertools.permutations(range(n)))
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    # (1) p=3, all 64 simple digraphs on 3 vertices, all refinements, all triples, literal formula (2)
    order=[(i,x) for i in range(24) for x in range(4)];T=triples(96);bad=0;Cs=set()
    allarcs=[(u,v) for u in range(3) for v in range(3) if u!=v]
    for mask in range(64):
        arcs=[a for i,a in enumerate(allarcs) if mask>>i&1]
        A0,A,g,L,z,labs=construct(3,arcs)
        a0=ttop(A0,order,T);a=ttop(A,order,T)
        Rs=rooted_all(g);assert len(Rs)==15
        rt=[ttop(R,order,T) for R in Rs]
        base={int((a0!=r).sum()) for r in rt};d=[int((a!=r).sum()) for r in rt]
        haus=max(min(d),max(d))                            # equation (2) with F(A)={A}
        Cs|=base;b=fas(3,arcs)
        if len(base)!=1 or haus!=min(base)+len(arcs)-2*b: bad+=1
    print('p=3 all 64 digraphs, 15 refinements, 142880 triples: failures',bad,'baseline values from',min(Cs),'to',max(Cs),flush=True)
