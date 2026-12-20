# Independent Python word->graph builder (lattice geometry) + SAT exact gamma, i.
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from fractions import Fraction as Fr
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def cells_from_word(w):
    # geometric: cell centre + entry direction; letters A,S,R turn +60,0,-60 relative to current dir
    pos=0; cells=[]; edges=[]
    def rec(c,d,parent):
        nonlocal pos
        ch=w[pos]; pos+=1; idx=len(cells); cells.append(c)
        if parent is not None: edges.append((parent,idx))
        outs={'E':[], 'A':[1], 'S':[0], 'R':[-1], 'F':[1,-1]}[ch]
        for t in outs:
            nd=(d+t)%6; rec((c[0]+D[nd][0],c[1]+D[nd][1]),nd,idx)
    rec((0,0),0,None)
    assert pos==len(w)
    return cells,edges
def graph(cells):
    corners={}
    def key(c,j):
        a=D[(j-1)%6]; b=D[j]
        return (Fr(3*c[0]+a[0]+b[0],3),Fr(3*c[1]+a[1]+b[1],3))
    E=set()
    for c in cells:
        ks=[key(c,j) for j in range(6)]
        for k in ks: corners.setdefault(k,len(corners))
        for j in range(6):
            u,v=corners[ks[j]],corners[ks[(j+1)%6]]; E.add((min(u,v),max(u,v)))
    return len(corners),E
def opt(V,E,indep):
    N=[{v} for v in range(V)]
    for u,v in E: N[u].add(v); N[v].add(u)
    for k in range(1,V+1):
        cl=[[x+1 for x in N[v]] for v in range(V)]
        if indep: cl+=[[-(u+1),-(v+1)] for u,v in E]
        card=CardEnc.atmost(lits=list(range(1,V+1)),bound=k,top_id=V,encoding=EncType.seqcounter)
        with Cadical153(bootstrap_with=cl+card.clauses) as s:
            if s.solve(): return k
for line in sys.stdin:
    w=line.split()[0]
    cells,te=cells_from_word(w); n=len(cells)
    assert len(set(cells))==n
    adj=sum(1 for i in range(n) for j in range(i+1,n) if (cells[i][0]-cells[j][0],cells[i][1]-cells[j][1]) in D)
    V,E=graph(cells)
    g=opt(V,E,False); i=opt(V,E,True)
    print(w,n,"tree" if adj==n-1 else "CONTACT","V",V,"E",len(E),"gamma",g,"i",i,"gap",i-g)
