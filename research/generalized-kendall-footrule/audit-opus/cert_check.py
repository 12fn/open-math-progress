# independent check of bounds.json, plus LP optimum; own h computation
import json
from fractions import Fraction as F
from itertools import permutations, combinations
B=json.load(open(__import__('pathlib').Path(__file__).resolve().parent.parent/'checks'/'bounds.json'))
def h(w):
    t=[]
    for i,x in enumerate(w): t.append(1+max([t[j] for j in range(i) if w[j]>x],default=0))
    return max(t)
want=[''.join(map(str,w)) for n in range(1,8) for w in permutations(range(n)) if h(w)>=5]
assert sorted(want)==sorted(B) and len(B)==len(set(want))==485
mx=0
for k,(y,T) in B.items():
    w=list(map(int,k)); n=len(w); y=[F(v) for v in y]; assert len(y)==n and all(0<=v<=F(9,4) for v in y); mx=max(mx,max(y))
    co={e:F(0) for e in combinations(range(n),2)}
    for i,j in co:
        if w[i]>w[j]: co[i,j]+=y[i]-y[j]-1     # b_i gets +, b_j gets -, K gets 1
    for a,b,c,v in T:
        v=F(v); assert v>=0 and len({a,b,c})==3
        i,j,l=sorted((a,b,c)); assert w[i]>w[j]>w[l]
        co[tuple(sorted((a,c)))]-=v; co[tuple(sorted((b,c)))]-=v; co[tuple(sorted((a,b)))]+=v
    assert min(co.values())>=0,k
print('485 ok, max potential',mx, 'counts',[sum(len(k)==n for k in B) for n in(5,6,7)])
