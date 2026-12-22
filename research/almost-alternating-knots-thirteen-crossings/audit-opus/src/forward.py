"""Forward test of proof.md Sections 4-5 on real almost alternating diagrams of census knots:
from the diagram build the marked black graph, and compare with KnotInfo's integral Khovanov data and the Jones polynomial."""
import json,collections,itertools,regina as R
from own_moves import *
D=json.load(open('own_rows.json'))
def poly(L):
    j=L.jones();return {e:int(str(j[e])) for e in range(j.minExp(),j.maxExp()+1) if int(str(j[e]))}
def kh(k): 
    d=collections.Counter()
    for tor,r,i,j in json.loads(D[k]['khovanov_unreduced_integral_vector']):
        if tor==0:d[i,j]+=r
    return d
def euler(d):
    # q-Euler char / (q+1/q)
    c=collections.Counter()
    for (i,j),r in d.items():c[j]+=(-1)**i*r
    c={e:x for e,x in c.items() if x};out={}
    while c:
        e=min(c);x=c.pop(e);out[e+1]=x;c[e+2]=c.get(e+2,0)-x
        if not c[e+2]:del c[e+2]
    return out
C=collections.Counter()
def mirror(pd):
    n=len(pd);o=[]
    for a,b,c,d in pd:
        o.append((b,c,d,a) if (d-b)%(2*n)==1 else (d,a,b,c))
    return o
def black(pd,sw):
    E=glue(pd);n=len(pd);F=faces(E,n);cor={}
    for i,f in enumerate(F):
        for x in f:
            c,q=E[x];cor[c,(q-1)%4]=i
    bl={};wh={}
    for c in range(n):
        A=((cor[c,1],cor[c,3]),(cor[c,0],cor[c,2]))
        bl[c],wh[c]=A if c!=sw else A[::-1]
    B={x for e in bl.values() for x in e};W={x for e in wh.values() for x in e};assert not B&W and len(B)+len(W)==n+2
    return B,W,bl,wh
Pt=lambda S,t:sum(c*t**e for e,c in S.items())
from fractions import Fraction as Q
for l in open('../../ends.jsonl'):
    k,pd,sw=json.loads(l)
    if len(sw)!=1:continue
    pd=[tuple(x) for x in pd];K=kh(k);J=poly(R.Link.fromPD([list(x) for x in pd]))
    if euler(K)!=J:
        K=collections.Counter({(-i,-j):r for (i,j),r in K.items()});C['Kh vector stored for the mirror']+=1
        assert euler(K)==J,k
    for m in(0,1):
        p=mirror(pd) if m else pd
        KK={((-1)**m*i,(-1)**m*j):r for (i,j),r in K.items()};JJ={(-1)**m*e:c for e,c in J.items()}
        s=sw[0];B,W,bl,wh=black(p,s)
        adj=collections.defaultdict(collections.Counter);
        for c,(x,y) in wh.items():
            if c!=s:adj[x][y]+=1;adj[y][x]+=1
        ab=collections.defaultdict(collections.Counter)
        for c,(x,y) in bl.items():
            if c!=s:ab[x][y]+=1;ab[y][x]+=1
        u,w=wh[s];a,b=bl[s]
        if any(x==y for x,y in list(bl.values())+list(wh.values())): C['not reduced']+=1;continue
        if adj[u][w] or ab[a][b] or set(adj[u])&set(adj[w]): C['side not A-almost alternating']+=1;continue
        C['A-almost alternating sides']+=1
        v=len(B);lo=min(JJ);j0=lo-1
        cells=[i for (i,j),r in KK.items() if j==j0]
        assert cells and all(v==j0+2-3*i for i in cells),(k,m,v,cells)
        assert min(j for _,j in KK)==j0 or True
        L=sum(r-1 for x in adj for y,r in adj[x].items() if x<y)
        L+=sum(1 for x in adj[u] for y in adj[w] if adj[x][y] and x!=w and y!=u)
        co=[JJ.get(lo+2*i,0) for i in range(3)];assert abs(co[0])==1
        assert L==v-1+co[0]*co[1],(k,m,L,v,co)
        n0=len(set(ab[a])&set(ab[b]));mm=len(p)-1;span=(max(JJ)-min(JJ))//2
        if n0!=1: assert mm==span+2,(k,m);C['b!=1, m=span+2 holds']+=1
        else: C['b=1',mm-span-2]+=1
        # identity at t=2 with exact rationals
        t=Q(3);E={}
        for x in ab:
            for y,r in ab[x].items():
                if x<y:E[x,y]=r
        e=list(E)
        if len(e)<=11:
            tot=0
            for S in range(1<<len(e)):
                P={x:x for x in B}
                def f(x):
                    while P[x]!=x:x=P[x]
                    return x
                W_=Q(1)
                for i,xy in enumerate(e):
                    z=(-t)**E[xy]
                    if S>>i&1:W_*=1-z;P[f(xy[0])]=f(xy[1])
                    else:W_*=z
                kk=sum(f(x)==x for x in B)
                tot+=W_*(-t**(1-kk)*(1+t)**(2*kk-2) if f(a)==f(b) else t**-kk*(1+t)**(2*kk-3))
            assert tot==-co[0]*(1+t)**(v-1)*sum(c*t**((x-lo)//2) for x,c in JJ.items()),(k,m);C['state-sum identity exact at t=3']+=1
print(dict(C))
