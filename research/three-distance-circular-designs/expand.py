"""Construct the two new circles, with aligned windows at position zero."""
from math import gcd
from array import array
from pathlib import Path

def starting_pair():
    row=next(list(map(int,r.split()))[1:] for r in Path('rows.txt').read_text().splitlines() if r.startswith("27 "))
    o=[z for j in range(26) for z in [26]+[(v+j)%26 for v in row]]
    s=list(map(int,Path('strong.txt').read_text().split()))
    s=s[82:]+s[:82]
    o=o[675:]+o[:675]
    names=dict(zip(o[:15],s[:15]))
    names.update(zip(sorted(set(o)-names.keys()),sorted(set(s)-set(names.values()))))
    return s,[names[x] for x in o]

def pad(a,count,extra):
    while count%4:
        a.extend([*extra,*a[-3:]])
        count-=5
    for _ in range(count//4):
        a.extend([extra[0],*a[-3:]])

def colours(L):
    u=[3,0,1,2]*3+[0,1,2]
    v=[-1,1,0,2,-2,1,0,2,-2,1,0,2,-1,1,0]
    pad(u,L-15,(3,4))
    pad(v,L-12,(2,-2))
    return u,v[:L]

def inflate(pair,q,b):
    if b<1 or gcd(b,6)!=1 or q not in (9,27):
        raise ValueError
    s,o=pair
    P=list(map(int,Path('nine.txt' if q==9 else 'join.txt').read_text().split()))
    a=P[0]
    def add(x,y):
        return sum(((x//i+y//i)%3)*i for i in (1,3,9) if i<q)
    def minus(x):
        return add(x,x)
    def neg(k):
        return minus(k%q)+q*minus(k//q)
    def T(y):
        # multiplication by X with X²=-1 or X³=X+1
        return add(3*y%q,(2*(y//3)%3 if q==9 else 4*(y//9)))
    def high(k,c):
        x,y=k%q,k//q
        return add(x,[0,y,minus(y),T(y),minus(T(y))][c])
    tab=[[high(k,c) for c in range(5)] for k in range(q*q)]
    cols={len(w):colours(len(w)) for w in pair}
    def build(full):
        out=array('I')
        k=x=y=0
        start=None
        for _ in range((q*b)**2):
            for j in range(5):
                if j==4:
                    diagonal=(k<q and y==0)
                    w=s if full or not diagonal else o
                    if start==None and not diagonal:
                        start=len(out)+3
                    end=len(w)
                else:
                    w=s
                    end=3*j+3
                u,v=cols[len(w)]
                h=tab[k]
                out.extend((w[i]*q+h[u[i]])*b+(x+v[i]*y)%b for i in range(3*j,end))
                if j==0 and k in (a,P[a]):y=(-y)%b
                if j==1 and x==0:k=neg(k)
                if j==2:
                    if k==a:y=(y+1)%b
                    if k==0:x=(x+1)%b
                if j==3:k=P[neg(k) if x==0 else k]
        if (k,x,y)!=(0,0,0):raise ValueError("did not close")
        return out[start:]+out[:start]
    return build(True),build(False)

def make(n):
    if n<=0 or n%243 or n%2==0:raise ValueError("expected an odd multiple of 243")
    b=n//243
    r=0
    while b%3==0:
        b//=3
        r+=1
    p=inflate(starting_pair(),27 if r%2 else 9,b)
    for _ in range(r//2):
        p=inflate(p,9,1)
    return p
