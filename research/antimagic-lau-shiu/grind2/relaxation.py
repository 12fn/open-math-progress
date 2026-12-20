"""Integer edge vector for the aggregate relaxation in Section 8.

The entries may repeat. This is not a labelling certificate.
"""
from fractions import Fraction as F
from pathlib import Path
import json

def targets(a,b,m):
    D=(m-b)&-(m-b)
    if not (a>=2 and a%2==0 and b>=3 and b%2==1 and b<m<4*b
            and m%2 and 3*m+4>=4*b and a%D==0 and (a,m)!=(2,4*b-1)):
        raise ValueError("requires an odd-m candidate")
    boundary=m==4*b-1
    if boundary and b<17 and a<100:
        with (Path(__file__).with_name('lab')/'bound.jsonl').open() as src:
            for A,B,L,H,V in map(json.loads,src):
                if (A,B)==(a,b):
                    return [(H,L,V)]+[(L,H,V)]*(a-1)
        raise ValueError("missing record")
    N=a*b
    q=N*(2*m+1)
    K=(2*m+2)*N+1
    z=F(1,D)
    if boundary:
        z+=14 if b>=17 else (2*a+b-1)//b
    X=b*(K-z)
    if (a*X).denominator!=1:raise ValueError("nonintegral total")
    if boundary:
        f=1
        lo=(a*b*(1+z)/(a-2)).__ceil__()
        delta=lo+(int(a*X)-lo)%a
    else:
        delta=1
        f=int(a*X)%a
    L=int(X)-((delta//a) if boundary else 0)
    H=L+delta
    if a*L+delta*f!=a*X:raise ValueError("wrong mean")
    # Compute in final coordinates, including the complement if required.
    if m<2*b:
        H,L=2*b*(q+1)-H,2*b*(q+1)-L
        X=2*b*(q+1)-X
    V=(2*m+1)*(q+1)-F(m-b,b)*X-L-H
    if V.denominator!=1:raise ValueError("third sum")
    return [(H,L,int(V))]*f+[(L,H,int(V))]*(a-f)

def divide(total,count):
    v,r=divmod(total,count)
    return [v+1]*r+[v]*(count-r)

def rows(a,b,m):
    for t,U,V in targets(a,b,m):
        path=divide((b*(U+V)-m*t)//2,b)
        def side(target,reverse):
            base=(b*target-sum(path))//(b*m)
            k=0
            for x in path:
                row=[base]*m
                for _ in range(target-x-m*base):
                    j=k%m
                    row[m-1-j if reverse else j]+=1
                    k+=1
                yield row
        for x,u,v in zip(path,side(U,False),side(V,True)):
            yield [x]+[y for pair in zip(u,v) for y in pair]
