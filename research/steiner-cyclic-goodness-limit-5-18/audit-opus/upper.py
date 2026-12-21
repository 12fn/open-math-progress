# Independent re-derivation of the weighting upper bound.
from fractions import Fraction as Fr
def params(v):
    t,r=divmod(v,18); H=(v-1)//2; K=(5*v+19)//18+1; M=H-2*t; B=4*M-2*t; C=B-6*t
    return t,r,H,K,M,B,C
def w(i,K,B,C):
    return max(-C,6*i-B) if i<K else max(Fr(C,2),2*B-6*i)
pred={1:lambda t:-12*(t-1),3:lambda t:-2*(t-1),7:lambda t:-18*t,9:lambda t:-8*t-4,13:lambda t:-6*t-6,15:lambda t:-14*t-16}
bad=[]
for v in range(37,6000):
    if v%6 not in (1,3): continue
    t,r,H,K,M,B,C=params(v)
    S=sum(w(i,K,B,C) for i in range(1,H+1))
    if S!=pred[r](t) or S>=0: bad.append((v,S,pred[r](t)))
    assert t<K<=M and 3*K<=v and C>0
    # exhaustive local inequality for all gap triples a<=b<=c, a+b+c=v, a+b>=K (K-good)
    if v<=400:
        for a in range(1,v//3+1):
            for b in range(a,(v-a)//2+1):
                c=v-a-b
                if c<b: continue
                # cyclic window containing triple: min a+b+1 points; K-good <=> a+b+1>K
                if a+b+1<=K: continue
                d=min(c,v-c)
                dists=[min(a,v-a),min(b,v-b),d]
                if sum(w(x,K,B,C) for x in dists)<0: bad.append(('local',v,a,b,c))
print('bad:',bad[:10],len(bad))
# distance multiplicity: each shorter distance i in 1..H occurs on exactly v unordered pairs
for v in (37,39,43,45,99):
    cnt=[0]*(v//2+1)
    for x in range(v):
        for y in range(x+1,v): cnt[min(y-x,v-y+x)]+=1
    assert cnt[1:]==[v]*(v//2), v
print('distance multiplicity ok')
# also check: is the bound K-1 the threshold where S first becomes negative? report S at K-1 (slack)
for v in (37,39,43,45,49,51):
    t,r,H,K,M,B,C=params(v); print(v,'U=',K-1,'S=',sum(w(i,K,B,C) for i in range(1,H+1)))
