#!/usr/bin/env python3
"""The worked examples of README.md in exact fractions.  Standard library only.
A model is given by its flow rates (from,to) and its leak rates.  The program computes the input-output equation
    det(sI-A) y = (cofactor) u
as two lists of coefficients, highest power of s first, and compares two models.
Usage: example.py            both pairs must agree
       example.py --altered  one leak rate of the second model is changed; the program must report a difference (exit code 1)"""
import sys
from fractions import Fraction as F
def matrix(n,flow,leak):
    A=[[F(0)]*n for _ in range(n)]
    for (j,i),r in flow.items(): A[i-1][j-1]+=r; A[j-1][j-1]-=r
    for j,r in leak.items(): A[j-1][j-1]-=r
    return A
def add(p,q,c=1): m=max(len(p),len(q)); p=[F(0)]*(m-len(p))+p; q=[F(0)]*(m-len(q))+q; return [x+c*y for x,y in zip(p,q)]
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for a,x in enumerate(p):
        for b,y in enumerate(q): r[a+b]+=x*y
    return r
def det(M):
    if not M: return [F(1)]
    t=[F(0)]
    for c in range(len(M)): t=add(t,mul(M[0][c],det([r[:c]+r[c+1:] for r in M[1:]])),(-1)**c)
    return t
def strip(p):
    while len(p)>1 and p[0]==0: p=p[1:]
    return p
def equation(n,flow,leak,i,o):
    A=matrix(n,flow,leak); M=[[[F(int(a==b)),-A[a][b]] for b in range(n)] for a in range(n)]
    N=[[M[r][c] for c in range(n) if c!=o-1] for r in range(n) if r!=i-1]
    return strip(det(M)),strip([(-1)**(i+o)*x for x in det(N)])
def rescale(n,flow,leak,keep):        # the rescaling of the proof for one hidden compartment r: d = chance of reaching the others before leaking
    r,=[v for v in range(1,n+1) if v not in keep]; out=sum(x for (j,i),x in flow.items() if j==r); d=F(out)/(out+leak.get(r,0))
    f={(j,i):x*(d if i==r else 1)/(d if j==r else 1) for (j,i),x in flow.items()}
    l={v:leak.get(v,0)+(1-d)*flow.get((v,r),0) for v in keep}
    return d,f,l
two=(2,1,1,dict(flow={(1,2):F(2),(2,1):F(1)},leak={1:F(1),2:F(1)}),dict(flow={(1,2):F(1),(2,1):F(2)},leak={1:F(2)}))
three=(3,1,2,dict(flow={(1,2):F(1),(1,3):F(2),(3,1):F(1)},leak={1:F(1),2:F(3),3:F(1)}),dict(flow={(1,2):F(1),(1,3):F(1),(3,1):F(2)},leak={1:F(2),2:F(3)}))
ok=True; show=lambda p: ' '.join(map(str,p))
for name,(n,i,o,X,Y) in (('two compartments',two),('three compartments',three)):
    if '--altered' in sys.argv[1:]: Y=dict(flow=Y['flow'],leak={**Y['leak'],1:Y['leak'][1]+F(1,100)})
    ex,ey=equation(n,**X,i=i,o=o),equation(n,**Y,i=i,o=o); same=ex==ey; ok&=same
    print(f"{name}: with extra leak [{show(ex[0])}] y = [{show(ex[1])}] u; without [{show(ey[0])}] y = [{show(ey[1])}] u; {'EQUAL' if same else 'DIFFERENT'}")
    if '--altered' not in sys.argv[1:]:
        d,f,l=rescale(n,**X,keep={i,o} if n==3 else {1}); good=f==Y['flow'] and l==Y['leak']; ok&=good
        print(f"   scale factor {d}; the rescaling of the proof gives exactly the second rate set: {good}")
if '--altered' not in sys.argv[1:]:   # response to one unit put into compartment 1 at time 0: y = (e^-t + 2 e^-4t)/3
    p=add([F(1,3)*x for x in (1,4)],[F(2,3)*x for x in (1,1)]); good=p==[1,2] and mul([F(1),F(1)],[F(1),F(4)])==[1,5,4]; ok&=good
    print("   (s+2)/((s+1)(s+4)) = (1/3)/(s+1) + (2/3)/(s+4):",good)
sys.exit(0 if ok else 1)
