"""(5.5) for the other lattices. For each vertex star: build the star graph, compute its exact number of
prescribed-source acyclic orientations, compare with prod(p-1)-2. Then the arithmetic for the refined values."""
from patches import T10
from itertools import product
from math import prod,sqrt
arch={'3.12.12':(3,12,12),'4.8.8':(4,8,8),'4.6.12':(4,6,12),'6.6.6':(6,6,6),'3.6.3.6':(3,6,3,6),'3.4.6.4':(3,4,6,4),'4.4.4.4':(4,)*4,
 '3.3.3.4.4':(3,3,3,4,4),'3.3.4.3.4':(3,3,4,3,4),'3.3.3.3.6':(3,3,3,3,6),'3^6':(3,)*6}
paper={'3.12.12':1.878922121,'4.8.8':2.140695143,'4.6.12':2.101638609,'6.6.6':2.2360679775,'3.6.3.6':2.714417617,'3.4.6.4':2.853638528,'4.4.4.4':3,
 '3.3.3.4.4':3.464101615,'3.3.4.3.4':3.464101615,'3.3.3.3.6':3.295097945,'3^6':4}
def star(ps):
    d=len(ps); E=[(0,i+1) for i in range(d)]; n=d+1
    for i,p in enumerate(ps):
        a=i+1; b=(i+1)%d+1; prev=a
        for _ in range(p-3): E.append((prev,n)); prev=n; n+=1
        E.append((min(prev,b),max(prev,b)))
    return n,E
for k,ps in arch.items():
    val=prod((p-1)**(1/p) for p in ps); assert abs(val-paper[k])<2e-9,(k,val)
    n,E=star(ps); M=prod(p-1 for p in ps); t=T10(n,E); assert t<=M-2
    print(f'{k:10s} product={val:.9f} matches paper; star: records allowed <= {M-2} of {M}; exact single-source count of the star = {t}')
print('dual vertex stars (all faces p-gons), degree d:')
for p,ds in ((3,(3,4,6,8,12)),(4,(3,4,6)),(5,(3,4,6))):
    for d in ds:
        n,E=star((p,)*d); M=(p-1)**d; t=T10(n,E); assert t<=M-2; print('  p',p,'d',d,'M-2 =',M-2,'exact',t)
# refined 4.6.12 value: 12-gon record O with a run square,hexagon,square,hexagon,square around it
c=0
for O in range(1,12):
    for r in product(range(1,4),range(1,6),range(1,4),range(1,6),range(1,4)):
        lo=[x==1 for x in r]; hi=[x==m for x,m in zip(r,(3,5,3,5,3))]
        if O==1 and any(lo[i] and lo[i+1] for i in range(4)): continue
        if O==11 and any(hi[i] and hi[i+1] for i in range(4)): continue
        c+=1
print('4.6.12 codes per 12 vertices',c,'vs refined threshold 9*805 =',9*805,'->',c**(1/12),'<',(9*805)**(1/12)); assert c<9*805
print('duals: [3.12^2] 6^(2/3)=%.6f  [4.8^2] 14^(1/2)=%.6f  [4.6.12] 14^(1/2)=%.6f < 2*7^(1/3)=%.6f'%(6**(2/3),14**.5,14**.5,2*7**(1/3)))
print('4.8.8 with the same exclusions, not disjoint: octagon row chain eigenvalue 10+sqrt(115) ->',(10+sqrt(115))**.25, 'vs 435^(1/8) =',435**.125)
v=[1.]*7
for _ in range(200):
    w=[3*sum(v)-(v[i] if i in (0,6) else 0) for i in range(7)]; lam=max(w); v=[x/lam for x in w]
print('  check top eigenvalue',lam,10+sqrt(115)); assert abs(lam-10-sqrt(115))<1e-9
assert 2137032648**8<435*10**72<2137032649**8
