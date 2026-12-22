"""decide.py versus enum_own.py; stationary (Sec 7), reversible (Sec 9), examples of Secs 5, 8, 11."""
import sys,random,itertools
sys.dont_write_bytecode=True
sys.path.insert(0,'../checks'); 
import decide, enum_own as O
from fractions import Fraction as Fr
from collections import Counter
import sympy as sp
# 1. decide.py comparison, parallel edges included
C=Counter(); rng=random.Random(11)
def cmp(n,E,supp):
    if not O.ok(n,E,supp): return
    g=dict(n=n,support=[s+1 for s in supp],edges=[[a+1,(b+1 if b<n else 0),l] for a,b,l in E])
    r=decide.solve(g); T,V,F=O.degs(n,E,supp); d=max(T)
    crit=len(T)==1 and V<={d,d-1}; cnt=O.closed(n,E,0)+O.closed(n,E,1)==n
    assert (r['robust_mean'],r['joint'])==(crit,cnt),(n,E,supp,r)
    C[n,crit,cnt]+=1
for n in (1,2):
    for k in range(1,n+1):
        for E in O.gen(n,tuple(range(k))): cmp(n,E,tuple(range(k)))
for n in (3,4,5):
    for E in O.rgen(n,None,30000,rng): cmp(n,E,tuple(range(rng.randint(1,n))))
print('decide.py agrees',dict(C))
# 2. symbolic
x=sp.symbols('x',positive=True); t=1/x
def moments(n,edges,rho):
    M=sp.zeros(n)
    for a,b,r in edges:
        M[a,a]+=r
        if b<n: M[a,b]-=r
    G=M.inv(method='ADJ').applyfunc(sp.cancel); u=sp.Matrix([rho])*G; h=G*sp.ones(n,1)
    return sp.factor(sum(u)), sp.factor(2*(u*h)[0]), G,M
k=sp.symbols('a b c h f g k',positive=True); a,b,c,hh,f,g,kk=k
Ed=[(0,1,a),(1,0,b),(1,2,c*x),(2,1,hh),(0,3,f*x),(3,0,g),(3,4,kk)]
m,s2,_,_=moments(4,Ed,[1,0,0,0])
print('generic mean',sp.expand(m)); sc=sp.expand(sp.cancel(x**2*(s2-m**2)))
print('x^3 coefficient',sp.factor(sc.coeff(x,3)),' x^2..0 only otherwise:',sp.Poly(sc,x).degree(),sc.coeff(x,-1))
u1={v:1 for v in k}; print('unit',sp.expand(m.subs(u1)),sp.expand(sc.subs(u1)))
# Sec 8 alpha example
d=sp.symbols('delta',positive=True)
m,s2,_,_=moments(3,[(0,1,d),(1,0,d),(0,2,2*x),(2,3,1)],[1,0,0]); print('sec8',sp.expand(m),sp.expand(sp.cancel(s2-m**2)))
# Sec 11 constructions p=1,2
def big(p):
    E=[];s=0;cur=0;n=1
    E.append((0,'0',x))
    for _ in range(p-1): E+= [(cur,n,1),(n,cur,x)];cur=n;n+=1
    E+=[(cur,n,1),(n,cur,1)];cur=n;n+=1
    for _ in range(p): E+=[(cur,n,x),(n,cur,1)];cur=n;n+=1
    return n,E
def small(p):
    E=[(0,'0',1),(0,1,x)]; n=1+p+1
    for i in range(p+1):
        v=1+i; E.append((v,v+1 if i<p else 0,x))
        if i: E.append((v,1,1))
    return n,E
for nm,fn in (('large x',big),('small x',small)):
    for p in (1,2,3):
        n,E=fn(p); E=[(i,(n if j=='0' else j),r) for i,j,r in E]
        m,s2,_,_=moments(n,E,[1]+[0]*(n-1)); print('sec11',nm,p,'n',n,sp.expand(m),'| ET^2 =',sp.expand(sp.cancel(s2)))
# series of both, p=1
n1,E1=big(1); n2,E2=small(1)
E=[(i,(n1 if j=='0' else j),r) for i,j,r in E1]+[(i+n1,(n1+n2 if j=='0' else j+n1),r) for i,j,r in E2]
m,s2,_,_=moments(n1+n2,E,[1]+[0]*(n1+n2-1)); print('both',sp.expand(m),sp.expand(sp.cancel(x**2*(s2-m**2))))
