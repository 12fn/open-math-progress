# Sanity search (auditor): adversarial local search over sorted size vectors for the cap word,
# exact OPT by branch-and-bound on integer-scaled sizes. Not a proof; the proof is the
# hand-verified linear argument + Lean upper4/upper5.
import json, random
from fractions import Fraction as F
W={int(k):v for k,v in json.load(open('words.json')).items()}
def opt(p,m):
    best=[sum(p)+1]; loads=[0]*m
    lb=max(p[0], -(-sum(p)//m))
    def rec(j):
        if best[0]==lb: return
        if j==len(p): best[0]=min(best[0],max(loads)); return
        seen=set()
        for i in range(m):
            if loads[i] in seen: continue
            seen.add(loads[i])
            if loads[i]+p[j]<best[0]:
                loads[i]+=p[j]; rec(j+1); loads[i]-=p[j]
    rec(0); return best[0]
def alg(p,m):
    L=[0]*m
    for j,x in enumerate(p): L[W[m][j]]+=x
    return max(L)
random.seed(1)
target={4:F(49,34),5:F(73,50)}
for m in (4,5):
    worst=F(0); wp=None
    for trial in range(120):
        n=random.randint(m,22 if m==4 else 30)
        p=sorted([random.choice([1,2,3,5,8,12,20,30,60])*random.randint(1,4) for _ in range(n)],reverse=True)
        cur=F(alg(p,m),opt(p,m))
        for step in range(150):
            q=p[:]; j=random.randrange(n); q[j]=max(0,q[j]+random.choice([-3,-1,1,3,5]))
            q=sorted(q,reverse=True)
            if sum(q)==0: continue
            r=F(alg(q,m),opt(q,m))
            if r>=cur: p,cur=q,r
        if cur>worst: worst,wp=cur,p
        assert cur<=target[m],(m,p,cur)
    print(m,'worst found',worst,float(worst),'bound',float(target[m]),'n=',len(wp))
