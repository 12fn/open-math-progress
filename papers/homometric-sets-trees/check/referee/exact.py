# Referee's own search for h, for all trees with at most 11 vertices, compared with the construction from every root.
# The trees are read from ../data/optima.tsv here. The referee had listed them with the package networkx.
from tree import *
from collections import defaultdict
def opt(D,n,root=None):
    M=1<<n; sig=[0]*M; pop=[0]*M
    # signature: integer with 8 bits per distance; root part appended
    row=[[1<<(6*int(D[i][j])) for j in range(n)] for i in range(n)]
    byk=defaultdict(lambda: defaultdict(list))
    for S in range(1,M):
        i=S.bit_length()-1; r=S^(1<<i); t=sig[r]; x=r
        while x: j=x&-x; t+=row[i][j.bit_length()-1]; x^=j
        if root is not None: t+=1<<(6*(n+int(D[root][i])))
        sig[S]=t; k=bin(S).count('1')
        if 2*k<=n: byk[k][t].append(S)
    for k in range(n//2,0,-1):
        for l in byk[k].values():
            for i in range(len(l)):
                for j in range(i):
                    if not l[i]&l[j]: return k
    return 0
def rooted(par,o):   # the same tree, renumbered from vertex o
    n=len(par); g=[[] for _ in par]
    for i in range(1,n): g[i].append(par[i]); g[par[i]].append(i)
    q=[o]; up={o:o}
    for x in q:
        for y in g[x]:
            if y not in up: up[y]=x; q.append(y)
    ix={v:i for i,v in enumerate(q)}
    return [ix[up[v]] for v in q]
rows=[r.split('\t') for r in open('../data/optima.tsv').read().splitlines()[2:]]
for n in range(2,12):
    cnt=0; mn=99; worstgap=0; mb=99; rt=0
    for r in rows:
        if int(r[0])!=n: continue
        T=[0]+[int(x) for x in r[2].split(',')]
        cnt+=1; D=dmat(T); ex=opt(D,n); mn=min(mn,ex); assert ex==int(r[3])
        for o in range(n):
            p=rooted(T,o); D=dmat(p)
            R=Rooted(p,False); A,B=R.witness(0); assert len(A)==R.b[0] and check(D,A,B,0)
            h=max(R.b[0],R.H[0]//2); assert 1<=h<=ex; worstgap=max(worstgap,ex-h); mb=min(mb,h)
            lemma_checks(R)
            if n<=9:
                ro=opt(D,n,0); assert R.b[0]<=ro<=ex; rt+=1
    print(f"n={n} trees={cnt} min exact={mn} min h over roots={mb} max(exact-h)={worstgap} rooted optima compared={rt}",flush=True)
