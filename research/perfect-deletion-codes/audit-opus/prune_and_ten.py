"""(a) author's prune in exclude.cpp must never fire on a sub-collection of a real cover. (b) section 9 step checks."""
import random
from itertools import product,combinations
from verify_codes import R,have
random.seed(1); n=0
def D(w): return {(w[i],w[j]) for i in range(len(w)) for j in range(i+1,len(w))}
for (l,q),ms in have.items():
    if l!=5: continue
    for m in ms:
        W=[tuple(map(int,s.split())) for s in open(f'{R}/5-{q}-{m}')]
        for _ in range(400):
            S=random.sample(W,random.randint(1,m)); left=set().union(*map(D,S)); s=len(S)
            pos=0
            for i in range(q):
                d=sum(a!=b and i in(a,b) for a,b in left); b=(i,i) in left
                pos+=2*b+(max(0,d-6*b)+3)//4
            assert left and sum(a==b for a,b in left)<=2*s and len(left)<=10*s and pos<=5*s; n+=1
print('prune never fires on',n,'true partial covers')
for w in product(range(5),repeat=5):
    if len(D(w))==10 and len(set(w))<5: assert w[0]==w[4] and len(set(w))==4
# at a vertex: 3 link edges, every link vertex of degree exactly 2 => triangle
for t in product(combinations(range(9),2),repeat=3):
    if all(sum(x in e for e in t) in(0,2) for x in range(9)): assert len(set(t))==3 and len(set().union(*t))==3
print('section 9 local claims ok')
