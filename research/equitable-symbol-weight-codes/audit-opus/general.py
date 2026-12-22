"""Test the general field method of claim (4) on small Q where a starter exists by brute force (far below the bound),
including a non-prime Q, plus exhaustive test of the parity obstruction."""
from itertools import combinations, permutations
from collections import Counter
from math import comb
def field(p,poly):          # poly: low coefficients of monic modulus
    a=len(poly); Q=p**a; d=lambda x:[x//p**i%p for i in range(a)]; e=lambda v:sum(c%p*p**i for i,c in enumerate(v))
    add=[[e([u+v for u,v in zip(d(x),d(y))]) for y in range(Q)] for x in range(Q)]
    def m(x,y):
        r=[0]*(2*a)
        for i,u in enumerate(d(x)):
            for j,v in enumerate(d(y)): r[i+j]+=u*v
        for i in range(2*a-1,a-1,-1):
            for j in range(a): r[i-a+j]-=r[i]*poly[j]
            r[i]=0
        return e(r[:a])
    mul=[[m(x,y) for y in range(Q)] for x in range(Q)]
    neg=[r.index(0) for r in add]; assert all(1 in mul[x] for x in range(1,Q)); return Q,add,mul,neg
def pw(mul,x,k):
    r=1
    for _ in range(k): r=mul[r][x]
    return r
def run(k,p,poly):
    Q,add,mul,neg=field(p,poly); sub=lambda x,y:add[x][neg[y]]; F=range(1,Q); K=sorted({pw(mul,x,k) for x in F})
    assert (Q-1)%k==0 and len(K)==(Q-1)//k
    col={}
    for x in F: col.setdefault(min(mul[x][u] for u in K),len(col)); 
    c=lambda x:col[min(mul[x][u] for u in K)]
    good=None; anyB=False
    for R in combinations(range(2,Q),k-1):
        B=(1,)+R
        if len({c(b) for b in B})<k: continue
        if any(v!=k-1 for v in [Counter(c(sub(x,y)) for x,y in permutations(B,2))[i] for i in range(k)]): continue
        anyB=True
        if len({frozenset(add[mul[u][b]][t] for b in B) for u in K for t in range(Q)})<len(K)*Q: continue
        for z in F:
            if z not in B and len({c(sub(b,z)) for b in B})==k: good=(B,z); break
        if good: break
    par='even/even' if k%2==0 and len(K)%2==0 else 'allowed'
    if not good: print(k,Q,par,'no usable B; difference identity ever met:',anyB); return
    B,z=good; cols=[]
    for a in range(Q):
        w=[None]*(k*Q)
        for j,h in enumerate(B):
            w[j*Q+a]=a
            for u in K:
                for b in B:
                    i=j*Q+add[a][mul[h][mul[u][b]]]; assert w[i] is None; w[i]=add[a][mul[h][mul[u][z]]]
        cols.append(w)
    for b in range(k-1):
        for s in range(Q):
            if b or s: cols.append([add[x][add[mul[j+1][s]][mul[b][mul[j+1][j+1]]]] for j in range(k) for x in range(Q)])
    W=list(zip(*cols)); n=k*Q-1; assert len(cols)==n
    assert all(sum(x==y for x,y in zip(u,v))==k-1 for u,v in combinations(W,2))
    assert all(sorted(Counter(w).values())==[k-1]+[k]*(Q-1) for w in W)
    bl=set()
    for co in cols:
        cell={}
        for i,r in enumerate(co): cell.setdefault(r,[]).append(i)
        assert len(cell)==Q and all(len(v)==k for v in cell.values()); bl|={tuple(v) for v in cell.values()}
    assert len(bl)==Q*n; print(k,Q,par,'simple GBTD verified, starter',B,'c',z)
run(3,7,[0]);run(3,13,[0]);run(3,2,[1,1,0,0]);run(3,19,[0]);run(3,5,[2,0])
run(4,13,[0]);run(4,29,[0]);run(4,37,[0]);run(5,31,[0]);run(5,41,[0])
run(4,17,[0]);run(4,3,[1,0]);run(4,5,[2,0]);run(4,41,[0]);run(6,13,[0]);run(6,5,[2,0])
