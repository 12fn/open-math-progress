"""Finite tests for the second distinct values. Python integers."""
from matrices import A,B,C,P,mul,power,eye
from pathlib import Path

def minus(x,y):
    return [[a-b for a,b in zip(r,s)] for r,s in zip(x,y)]
def low(m):
    return min(map(min,m))
def trace(m):
    return sum(r[i] for i,r in enumerate(m))
def between(a,m):
    return mul(mul(a,m),a)
def change(x):
    return minus(between(D,x),mul(DD,x))

D=mul(B,P)
DD=power(D,2)
a,b=power(A,3),power(B,3)
data={
'AB-BB':low(between(a,mul(minus(A,B),B))),
'AB-BC':low(between(a,minus(mul(A,B),mul(B,C)))),
'ABA-BBC':low(between(b,minus(between(A,B),mul(power(B,2),C)))),
'A-C':low(between(power(B,5),minus(A,C)))}

L=power(B,8)
data['short-short']=min(trace(mul(change(power(B,p)),power(B,q)))
    for p in range(1,16) for q in range(p,16) if p+q>=9)
data['short-long']=min(low(between(L,change(power(B,p)))) for p in range(1,16))
values=[]
for i in range(8):
    for j in range(8):
        unit=[[0]*8 for k in range(8)]
        unit[i][j]=1
        values.append(low(between(L,change(between(L,unit)))))
data['long-long']=min(values)
Path('certificates/runner.txt').write_text(''.join(f'{name} {v}\n' for name,v in data.items()))

# Exploratory two-run family, encoded by the two changes in orientation.
with Path('certificates/two-runs.txt').open('w') as file:
    for n in range(5,41):
        print(n,*(trace(mul(mul(mul(D,power(B,d-1)),D),power(B,n-d-1)))
                  for d in range(1,1+n//2)),file=file)
