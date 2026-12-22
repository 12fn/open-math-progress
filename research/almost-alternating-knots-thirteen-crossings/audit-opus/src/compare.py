"""Compare my unpruned survivors with the author's, up to marked isomorphism; then realise the planar
ones as actual one-switch diagrams with my own medial code and compare Jones and HOMFLY via Regina."""
import sys,itertools,json,collections,networkx as nx,regina as R
from own_moves import *
v=int(sys.argv[1]);D=json.load(open('own_rows.json'))
pi=sys.argv[2] if len(sys.argv)>2 else 'pad%d'%v
perms=[(a,1-a)+q for a in(0,1) for q in itertools.permutations(range(2,v))]
def canon(E): return min(tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),m) for (a,b),m in E.items())) for p in perms)
mine=set();raw=0
pairs=[(i,j) for i in range(v) for j in range(i+1,v) if j>1]
memo={}
def cc(E):
    k=tuple(sorted(E.items()))
    if k not in memo: memo[k]=canon(E)
    return memo[k]
def read(l,pairs):
    q=l.split();s=int(q[2]);assert q[3]=='0'
    return q[1],dict(zip([p for i,p in enumerate(pairs) if s>>i&1],map(int,q[4:]),strict=True))
for l in open(pi):
    raw+=1
    if l.split()[3]!='0':continue
    k,E=read(l,pairs);mine.add((k,cc(E)))
his=set()
hp=list(itertools.combinations(range(v),2))[1:]
for l in open('../../b%d'%v):
    k,E=read(l.replace('survivor','S'),hp);his.add((k,cc(E)))
print('v',v,'mine raw',raw,'mine up to iso',len(mine),'author up to iso',len(his),'author not in mine',len(his-mine),'mine not in author',len(mine-his))
def medial(E):
    G=nx.Graph([(a,b) for a,b in E]+[(0,1)]);ok,em=nx.check_planarity(G)
    if not ok:return None
    n=0;ids={}
    for e,m in list(E.items())+[((0,1),1)]: ids[e]=list(range(n,n+m));n+=m
    rot={x:[] for x in G}
    for x in G:
        for y in reversed(list(em.neighbors_cw_order(x))):
            if x<y: rot[x]+=[(i,3,0) for i in ids[x,y]]
            else:   rot[x]+=[(i,1,2) for i in reversed(ids[y,x])]
    flip=ids[(0,1)][0];g={}
    P=lambda i,p:(i,(p+(i==flip))%4)
    for x in rot:
        for a,b in zip(rot[x],rot[x][1:]+rot[x][:1]):
            u,w=P(a[0],a[1]),P(b[0],b[2]);g[u]=w;g[w]=u
    faces(g,n)
    try:return trace(g,min(g))
    except AssertionError:return None if False else 'link'
C=collections.Counter();inv={}
def I(pd):
    L=R.Link.fromPD([list(x) for x in pd]);M=R.Link(L);M.reflect()
    return {(str(X.jones()),str(X.homflyAZ())) for X in(L,M)}
dm={};bad=set()
for k,c in mine:
    E={(a,b):m for a,b,m in c}
    if c not in dm:
        p=medial(E);dm[c]=p if p in(None,'link') else (len(p),alternating(p),I(p))
    p=dm[c];k=k.split('/')[0];tag='in author' if any((k+'/'+s,c) in his for s in'01') else 'only mine'
    if p is None: C[tag,'nonplanar']+=1;continue
    if p=='link': C[tag,'several components']+=1;continue
    assert not p[1]
    if k not in inv: inv[k]=I(json.loads(D[k]['pd_notation']))
    J=lambda s:{x[0] for x in s}
    if inv[k]&p[2]: C[tag,'JONES AND HOMFLY AGREE']+=1;bad.add((k,c))
    elif J(inv[k])&J(p[2]): C[tag,'Jones equal, HOMFLY differs']+=1
    else: C[tag,'Jones differs']+=1
for x in sorted(C.items()):print('  ',x)
print('  unresolved knots',len({k for k,_ in bad}));json.dump(sorted({k for k,_ in bad}),open('bad%d.json'%v,'w'))
