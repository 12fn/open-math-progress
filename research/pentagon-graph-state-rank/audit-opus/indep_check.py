# Independent audit checks (does not import any project code).
import itertools
from fractions import Fraction as Fr
B=[0,1]
T={x:(-1)**(x[0]*x[1]+x[1]*x[2]+x[2]*x[3]+x[3]*x[4]+x[4]*x[0]) for x in itertools.product(B,repeat=5)}
# graph state from circuit: CZ on ring edges applied to |+>^5 (amplitudes x 2^(5/2), exact ints)
psi=[1]*32
for (i,j) in [(0,1),(1,2),(2,3),(3,4),(4,0)]:
    psi=[psi[k]*(-1)**(((k>>(4-i))&1)*((k>>(4-j))&1)) for k in range(32)]
assert psi==[T[x] for x in itertools.product(B,repeat=5)]
print("state = 2^(5/2) * CZ-ring|+>^5; norm^2 =",Fr(sum(a*a for a in psi),32))
# six-term decomposition, exact
Z=lambda i:(lambda x:int(x==i)); X=lambda i:(lambda x:(-1)**(i*x))
terms=[(1,[X(u),Z(u),X(u^v),Z(v),X(1-v)]) for u in B for v in B]+[(2,[Z(0),X(w),Z(w),X(1-w),Z(1)]) for w in B]
for x in T:
    s=sum(c*f[0](x[0])*f[1](x[1])*f[2](x[2])*f[3](x[3])*f[4](x[4]) for c,f in terms)
    assert s==T[x]
print("6-term decomposition exact on all 32 entries")
# L identity: sum_b' (-1)^{b b'} T[a b' c d e] = 2[b=a^c](-1)^{cd+de+ea}
for a,b,c,d,e in itertools.product(B,repeat=5):
    lhs=sum((-1)**(b*bp)*T[(a,bp,c,d,e)] for bp in B)
    assert lhs==2*(b==a^c)*(-1)**(c*d+d*e+e*a)
# decoder
for a,c,ap,cp in itertools.product(B,repeat=4):
    v=Fr(1,8)*sum((-1)**(cp*d+e*ap+d*e)*2*(-1)**(c*d+d*e+e*a) for d in B for e in B)
    assert v==(a==ap and c==cp)
print("L identity and decoder M verified")
# Combinatorial lemmas, brute force over all local supports
supps=[(0,),(1,),(0,1)]
def odd_count(sa,sb,sc): return sum((x+y+z)%2 for x in sa for y in sb for z in sc)
def sc(sa,sb,sc_): return (len(sa)==1)+(len(sc_)==1)+2*(len(sb)==1)
for S in itertools.product(supps,repeat=3):
    o=odd_count(*S); s=sc(*S)
    if o==0: assert s==4 and len([1 for x in S[0] for y in S[1] for z in S[2]])==1 and (S[0][0]+S[1][0]+S[2][0])%2==0
    if o<=1: assert s>=2
    if o<=2: assert s>=1
print("support/score lemmas verified over all 27 patterns")
# demand table: per-triple min total over N
dem=[]
for N in range(6):
    per = 0 if N>=3 else {0:4,1:2,2:1}[N]
    dem.append(4*N+(5-N)*per)
print("demand",dem,"min",min(dem))
# capacity per (term,site): endpoint twice scores |supp v|==1, middle scores 2*[|supp Hv|==1]
# Over all nonzero support patterns of v and Hv (v nonzero => not both singletons)
import random
best=0
for v in [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,-1)]:
    Hv=(v[0]+v[1],v[0]-v[1])
    e=int(sum(1 for t in v if t!=0)==1); m=int(sum(1 for t in Hv if t!=0)==1)
    assert not(e and m)
    best=max(best,2*e+2*m)
print("per (term,site) capacity",best,"total",25*best, "55>50:",5*min(dem)>25*best)
