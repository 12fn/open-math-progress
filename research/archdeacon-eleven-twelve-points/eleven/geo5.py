# rotation systems of straight-line drawings of K5, canonical form as in types.cpp
import math,random
from itertools import permutations
def canon(x):
    n=len(x);best=None
    for p in permutations(range(n)):
        q=[0]*n
        for i in range(n):q[p[i]]=i
        for f in (0,1):
            s=''
            for i in range(n):
                r=[p[u] for u in x[q[i]]]
                if f:r.reverse()
                k=r.index(min(r));r=r[k:]+r[:k];s+=''.join(map(str,r))
            if best is None or s<best:best=s
    return best
def rot(P):
    return [sorted((j for j in range(len(P)) if j!=i),key=lambda j:math.atan2(P[j][1]-P[i][1],P[j][0]-P[i][0])) for i in range(len(P))]
sets={'hull5':[(0,0),(4,0),(5,3),(2,5),(-1,3)],'hull4':[(0,0),(10,0),(10,10),(0,10),(4,3)],'hull3':[(0,0),(20,0),(9,20),(8,4),(11,7)]}
for k,P in sets.items():print(k,canon(rot(P)))
random.seed(1);print(sorted({canon(rot([(random.random(),random.random()) for _ in range(5)])) for _ in range(150)}))
