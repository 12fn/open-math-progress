import json,collections,regina as R
from own_moves import *
from lower_own import jon,kh,D,N
G={k for k in N if N[k][6]=='graph'};want=set();C=collections.Counter()
for k in G:
    j=R.Link.fromPD(json.loads(D[k]['pd_notation'])).jones();a,b=j.minExp(),j.maxExp();c=[int(str(j[e])) for e in range(a,b+1,2)]
    free=[(i,q) for t,r,i,q in kh(k) if t==0 and r]
    ok=lambda F:min(q for i,q in F)<=a-1 and sum((-1)**i for i,q in F)is not None
    eu=collections.Counter()
    for t,r,i,q in kh(k):
        if t==0:eu[q]+=(-1)**i*r
    lhs=collections.Counter()
    for x,y in zip(range(a,b+1,2),c):lhs[x+1]+=y;lhs[x-1]+=y
    clean=lambda d:{x:y for x,y in d.items() if y}
    if clean(eu)!=clean(lhs):
        free=[(-i,-q) for i,q in free];C['workbook Kh mirrored']+=1
        assert {-x:y for x,y in clean(eu).items()}==clean(lhs),k
    for m in(0,1):
        h=c[::-1] if m else c;lo=-b if m else a;F=[(-i,-q) for i,q in free] if m else free
        if abs(h[0])!=1:C['nonunit']+=1;continue
        I={i for i,q in F if q==lo-1};assert I,k
        if len(I)>1:C['two cells']+=1;continue
        v=lo-1+2-3*I.pop()
        if v<3:C['v<3']+=1;continue
        C['graph']+=1;want.add((v,k,m,tuple(h)))
F=set()
for l in open('../../forced'):
    q=l.split();F.add((int(q[0]),q[1],int(q[2]),tuple(map(int,q[3:]))))
print(len(G),dict(C),'my forced set == author forced',want==F,'max v',max(x[0] for x in want))
