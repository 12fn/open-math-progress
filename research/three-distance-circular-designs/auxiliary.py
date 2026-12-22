"""Verify the extra finite inputs of the proof, separately from construction."""
from itertools import product
from pathlib import Path
from check import readcert

def load():
    return tuple(list(map(int,Path(f+'.txt').read_text().split())) for f in ('strong','nine','join'))

def require(b,reason):
    if not b:
        raise ValueError(reason)

def strong(s):
    require(len(s)==729,"strong length")
    for d in (1,2,3):
        require(set(zip(s,s[d:]+s[:d]))==set(product(range(27),repeat=2)),f"strong lag {d}")

def form(i,a,q):
    x,y=i%q,i//q
    return sum((((x//b)%3 + a*((y//b)%3))%3)*b for b in (1,3,9) if b<q)

def join(q,p):
    N=q*q
    require(sorted(p)==list(range(N)),"not permutation")
    i=0
    for t in range(1,N+1):
        i=p[i]
        require((i==0)==(t==N),"wrong period")
    for r in range(3):
        for l in range(r,3):
            pairs={(form(i,l,q),form(p[i],r,q)) for i in range(N)}
            require(len(pairs)==N,f"join {l},{r}")
    a=p[0]
    opposite=sum((-(a//i%3)%3)*i for i in (1,3,9,27,81,243) if i<N)
    require((a,p[a],opposite)=={9:(32,70,61),27:(416,472,586)}[q],"sign positions")
    require(opposite not in (a,p[a]),"sign positions")
    print(q,"cycle and six projections passed",a,p[a],opposite)

def ordinary():
    row=dict(readcert("rows.txt",17,33))[27]
    return [v for r in range(26) for v in [26]+[(x+r)%26 for x in row]]

def align(s,o):
    for word in [s[82:97],o[675:690]]:
        require([word.index(x) for x in word]==list(range(13))+[4,14],"wrong pattern")

# Table in the proof, with symbols 3 and 4 denoting T and -T.
FIELD = [3,0,1,2,3,0,1,2,3,0,1,2,0,1,2]
RING = [-1,1,0,2,-2,1,0,2,-2,1,0,2,-1,1,0]

def slopes(f,r):
    def separate(x):
        return all(a not in x[i+1:i+4] for i,a in enumerate(x))
    require(len(f)==len(r)==15 and f[9:]==[0,1,2]*2,"field endpoints")
    require(separate(f[:12]) and separate(r) and all(-2<=x<=2 for x in r),"slopes")
    for i in range(3):
        for j in range(i+1):
            require(1<=abs(r[i]+r[3+j])<=4,"negative sign")
    for w in [[3,0,1,2],[3,4,0,1,2]]:
        require(separate(f[-3:]+w+f[:3]),"field tail")
    for w in [[2,-1,1,0],[2,-2,-1,1,0]]:
        require(w[-3:]==r[:3]==r[-3:] and separate(r[-3:]+w),"ring tail")

if __name__=="__main__":
    s,p,r=load()
    strong(s)
    slopes(FIELD,RING)
    align(s,ordinary())
    print("Strong 27 and 15-letter match passed")
    join(9,p)
    join(27,r)
