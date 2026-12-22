from mirror import *; from t8 import rules,acc
import random
f=F
print('invariance of combinatorics on 2<d<3')
ref=None
for d in (f(201,100),f(9,4),f(7,3),f(5,2),f(8,3),f(11,4),f(299,100)):
    m=Mirror([f(0),d],[f(0)],(f(2),)*4)
    # canonical labels by sorted centroid order
    k=sorted(range(15),key=lambda i:[(0 if v[0]<d/2 else 1, v[1]) for v in sorted(m.P[i])]+[]);L={i:j for j,i in enumerate(k)}
    sig=(frozenset(frozenset(L[x] for x in S) for S in m.cells),len(m.edges),len(m.pairs));print(d,len(m.cells),len(m.edges),len(m.pairs),m.nregions,ref is None or sig==ref);ref=ref or sig
print('all-short arrays')
for M,n,d,mar in ((1,2,f(5,2),f(11,10)),(2,2,f(5,2),f(11,10)),(2,2,f(299,100),f(101,100)),(1,4,f(5,2),f(11,10)),(3,3,f(5,2),2),(3,3,f(29,10),f(11,10)),(2,4,f(9,4),2),(3,4,f(5,2),2),(4,4,f(5,2),2)):
    m=Mirror(acc([d]*(n-1)),acc([d]*(M-1)),(mar,)*4);R,T=rules(m,lambda a,b:abs(a[0]-b[0])+abs(a[1]-b[1])<3)
    assert len(R)==M*n-1 and len({x for r in R for x in r})==2*len(R)
    S=m.solver()
    lit={e:m.l(m.long[e],e) for e in m.pl}
    for e in m.pl:
        for x,y in m.forced(e,1): S.add_clause([-lit[e],m.l(x,y)]);S.add_clause([lit[e],-m.l(x,y)])
    ok=all(not S.solve([lit[u],lit[v]]) and not S.solve([-lit[u],-lit[v]]) for u,v in R)
    any_=S.solve();c=None
    if len(m.pl)<=24 and any_:
        c=0
        while S.solve() and c<20000:
            mod=set(S.get_model());S.add_clause([-lit[e] if lit[e] in mod else lit[e] for e in m.pl]);c+=1
    print(f'{M}x{n} pitch {d} margin {mar}: R={len(R)}=mn-1, every pair forced opposite: {ok}; some word folds: {any_}; number folding {c} (cap 20000) of 2^{len(m.pl)}',flush=True)
print('one dir short'); 
for M,n in ((2,2),(3,3),(2,3),(3,2),(4,3)):
    m=Mirror(acc([f(5,2)]*(n-1)),acc([4]*(M-1)),(f(2),)*4);R,T=rules(m,lambda a,b:abs(a[0]-b[0])+abs(a[1]-b[1])<3);print(M,n,len(R),(M+1)*(n-1)//2)
