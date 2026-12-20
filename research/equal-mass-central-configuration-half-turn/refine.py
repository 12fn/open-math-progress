"""Produce an untrusted integer witness from the discovery output."""
from decimal import Decimal as D, getcontext
import json
from pathlib import Path

getcontext().prec = 90
S = 10**40
n = 14

def inverse(a):
    m = [row[:] + [D(i == j) for j in range(n)] for i,row in enumerate(a)]
    for k in range(n):
        q = max(range(k,n),key=lambda i:abs(m[i][k]))
        m[k],m[q]=m[q],m[k]
        m[k]=[x/m[k][k] for x in m[k]]
        for i in range(n):
            if i!=k:
                m[i]=[x-m[i][k]*y for x,y in zip(m[i],m[k])]
    return [row[n:] for row in m]

def prepare(p):
    f=p[:]
    a=[[D(i==j) for j in range(n)] for i in range(n)]
    t=[]
    for i in range(0,n,2):
        row=[]
        for sign in (1,-1):
            for j in range(0,n,2):
                if i==j and sign==1:
                    row.append(D(0))
                    continue
                x,y=[p[i+b]-sign*p[j+b] for b in range(2)]
                r=1/(x*x+y*y).sqrt()
                row.append(r)
                for b,u in enumerate([x,y]):
                    f[i+b]-=r**3*u
                    for k,v in enumerate([x,y]):
                        h=(b==k)*r**3-3*r**5*u*v
                        a[i+b][i+k]-=h
                        a[i+b][j+k]+=sign*h
        t.append(row)
    # Add, rather than replace, one component to fix rotation.
    f[1]+=p[1]
    a[1][1]+=1
    return f,inverse(a),t

def ints(v):
    return [round(S*z) for z in v]

p=list(map(D, Path('seed.txt').read_text().split()))
for _ in range(5):
    f,b,t=prepare(p)
    p=[x-sum(u*y for u,y in zip(row,f)) for x,row in zip(p,b)]
f,b,t=prepare(p)
print("Heuristic residual and inverse max entry",max(map(abs,f)),max(abs(q) for row in b for q in row))
Path('witness.json').write_text(json.dumps(dict(center=ints(p),inverse=list(map(ints,b)),recip=list(map(ints,t))),indent=2)+'\n')
Path('point.txt').write_text(''.join(f'{x}\n' for i,x in enumerate(ints(p)) if i!=1))
