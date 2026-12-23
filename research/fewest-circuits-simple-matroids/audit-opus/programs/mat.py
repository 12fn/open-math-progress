import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
# known and random matroids: S_q >= T'_q (odd rank), S_q >= 0 (all); plus delta() of planes by listing all extensions
import random,sys
from itertools import combinations,product
from math import comb
random.seed(1)
def circuits(m,r,isdep): # isdep(tuple)->bool ; minimal dependent sets, sizes 3..r+1
    C=[];good=[frozenset(c) for c in combinations(range(m),2)];
    prev=set(good)
    for k in range(3,r+2):
        cur=set()
        for A in prev:
            a=max(A)
            for x in range(a+1,m):
                B=A|{x}
                if all((B-{y}) in prev for y in A):
                    if isdep(B): C.append(B)
                    else: cur.add(B)
        prev=cur
    return C
def rk(vs,p):
    vs=[list(v) for v in vs];r=0
    for c in range(len(vs[0]) if vs else 0):
        i=next((i for i in range(r,len(vs)) if vs[i][c]%p),None)
        if i is None: continue
        vs[r],vs[i]=vs[i],vs[r];iv=pow(vs[r][c],-1,p);vs[r]=[x*iv%p for x in vs[r]]
        for j in range(len(vs)):
            if j!=r and vs[j][c]%p: f=vs[j][c];vs[j]=[(x-f*y)%p for x,y in zip(vs[j],vs[r])]
        r+=1
    return r
def PG(r,p):
    out=[]
    for v in product(range(p),repeat=r):
        nz=[x for x in v if x]
        if nz and nz[0]==1: out.append(v)
    return out
def Tp(q): return {4:1,5:4,6:14}.get(q,comb(q,3)-q+2)
low={};nt=0
def test(name,c,m,r,F7=True):
    global nt;nt+=1
    for q in range(1,m+3):
        S=c-comb(q,2)*m+comb(q+1,3)*r
        assert S>=0,(name,q,S)
        if r%2 and q>=2: assert S>=(Tp(q) if (F7 or q in(4,)) else comb(q,3)-q+2),(name,q,S)
        low[(r%2,q)]=min(low.get((r%2,q),10**9),S)
def vec(name,V,p):
    r=rk(V,p);m=len(V);C=circuits(m,r,lambda B:rk([V[i] for i in B],p)<len(B));test(name,len(C),m,r,p==2);
    for tr in range(3,r): # truncations: circuits of size<=tr, plus independent (tr+1)-sets without small circuit
        sm=[c for c in C if len(c)<=tr]
        ind=sum(1 for B in combinations(range(m),tr+1) if not any(c<=set(B) for c in sm)) if m<=11 else None
        if ind is not None: test(name+' trunc',len(sm)+ind,m,tr)
    return len(C),m,r
def graph(edges,n): return [tuple(1 if i==a else -1 if i==b else 0 for i in range(n)) for a,b in edges]
P=[('PG22',PG(3,2),2),('PG23',PG(3,3),3),('PG32',PG(4,2),2),('AG23',[v for v in PG(3,3) if v[0]],3),('AG32',[v for v in PG(4,2) if v[0]],2),('PG25part',PG(3,5)[:18],5)]
for n in(4,5,6): P.append((f'K{n}',graph(list(combinations(range(n),2)),n),101) if n<6 else ('K6',graph(list(combinations(range(n),2)),n),101))
P.append(('K33',graph([(a,b) for a in range(3) for b in range(3,6)],6),101))
P.append(('Petersen',graph([(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)],10),101))
for g,p in((2,3),(4,5),(3,7),(6,7)): # Dowling rank 3 over a multiplicative subgroup
    H=[x for x in range(1,p) if pow(x,g,p)==1]
    D=[(1,0,0),(0,1,0),(0,0,1)]+[t for h in H for t in((1,-h%p,0),(0,1,-h%p),(1,0,-h%p))]
    P.append((f'Dowling3,{g}',D,p))
    if g==2: P.append(('Dowling4,2',[tuple(int(i==j) for i in range(4)) for j in range(4)]+[tuple(1 if i==a else -h%p if i==b else 0 for i in range(4)) for a,b in combinations(range(4),2) for h in H],p))
for p in(3,5,7): P.append((f'Reid{p}',[(1,0,0),(0,1,0),(0,0,1)][:1]+[(0,1,0)]+[(1,i,0) for i in range(1,p)]+[(1,i,1) for i in range(0,2)]+[(0,0,1)],p))
P.append(('R10',[tuple(int(i==j) for i in range(5)) for j in range(5)]+[tuple(1 if (i-j)%5 in(0,1,4) else 0 for i in range(5)) for j in range(5)],2))
for nm,V,p in P: print(nm,vec(nm,V,p),flush=True)
# random subsets with annealing to low circuits
def cc(V,p):
    r=rk(V,p);return len(circuits(len(V),r,lambda B:rk([V[i] for i in B],p)<len(B))),r
for it in range(1500):
    p=random.choice((2,2,3,3,5,7));r=random.choice((3,4,5,6,7));A=PG(r,p) if p**r<3000 else PG(min(r,5),p)
    m=random.randint(r+1,11)
    if len(A)<m: continue
    # biased choice: closed under third points of lines
    V=random.sample(A,2)
    while len(V)<m:
        if random.random()<.6:
            a,b=random.sample(V,2);x=random.randrange(1,p);v=tuple((s+x*t)%p for s,t in zip(a,b));l=next((z for z in v if z),None)
            if l is None: continue
            iv=pow(l,-1,p);v=tuple(z*iv%p for z in v)
        else: v=random.choice(A)
        if v not in V: V.append(v)
    vec('rand',V,p)
# sparse paving (mostly non-representable) incl. Vamos
v=[{0,1,2,3},{0,1,4,5},{2,3,4,5},{2,3,6,7},{4,5,6,7}]
test('Vamos',5+sum(1 for B in combinations(range(8),5) if not any(c<=set(B) for c in v)),8,4)
for it in range(1500):
    r=random.choice((3,4,5,6,7));m=random.randint(r+2,12);C=[]
    cand=[frozenset(random.sample(range(m),r)) for _ in range(400)]
    for c in cand:
        if all(len(c&d)<=r-2 for d in C): C.append(c)
    test('sp',len(C)+sum(1 for B in combinations(range(m),r+1) if not any(c<=set(B) for c in C)),m,r)
print('matroids tested',nt);print('least S (odd rank) by q',[(q,low[(1,q)],Tp(q)) for q in range(2,12)])
# delta of rank-3 planes: all extensions y in the closure
def delta(v,lines):
    # lines: list of sets size>=3; add 2-point lines
    L=[frozenset(l) for l in lines];pairs={frozenset(c) for l in L for c in combinations(l,2)}
    L+= [frozenset(c) for c in combinations(range(v),2) if frozenset(c) not in pairs]
    col=lambda B:any(set(B)<=l for l in L)
    best=10**9
    for p in range(v): # parallel
        c=1+sum(1 for B in combinations(range(v),2) if p not in B and col(set(B)|{p}))
        c+=sum(1 for B in combinations(range(v),3) if p not in B and not any(col(t) for t in combinations(set(B)|{p},3)))
        best=min(best,c)
    new=[10**9]
    def rec(i,ch,us): # y on pairwise disjoint set of lines
        if i==len(L):
            on={}
            for t,l in enumerate(ch):
                for x in l: on[x]=t
            c=sum(comb(len(l),2) for l in ch)
            c+=sum(1 for B in combinations(range(v),3) if not col(B) and not any(a in on and b in on and on[a]==on[b] for a,b in combinations(B,2)))
            new[0]=min(new[0],c);return
        rec(i+1,ch,us)
        if not(L[i]&us): rec(i+1,ch+[L[i]],us|L[i])
    rec(0,[],frozenset());return best,new[0]
F=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
pl={'F7':(7,F),'F7-':(7,F[:6]),'K4':(6,[(0,1,2),(0,3,4),(1,3,5),(2,4,5)]),'4^2':(7,[(0,1,2,3),(0,4,5,6)]),'3^3 4':(7,[(0,1,2,3),(0,4,5),(1,4,6),(2,5,6)])}
for q in(3,4,5,6,7,8): pl[f'P{q+2}']=(q+2,[tuple(range(q)),(0,q,q+1)])
dl={k:delta(v,l) for k,(v,l) in pl.items()}
for k,x in dl.items(): print('delta',k,'(parallel, new) =',x,flush=True)
assert nt==4915 and [min(x) for x in dl.values()]==[8,9,5,7,9,3,5,8,12,17,23]
