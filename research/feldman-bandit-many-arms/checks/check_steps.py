"""The steps of the proof (proof.md, section 2) on random examples with exact fractions: the interchange identity (1), the base
formula (3), and the statements Rule_n, Mono_n, Cross_n for n = 0, 1, 2. Three or four arms, two or three results, several good
arms, utilities with (C), a zero in the good law allowed, repeated and zero odds allowed.
usage: python3 check_steps.py"""
import sys,random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as Q
from itertools import combinations
from math import prod
random.seed(20261224)
REQUIRE_T_BELOW_B=True      # Cross_n is stated only for T <= B'
class Problem:
    def __init__(s,m,vals,f,g,phi,c): s.m,s.vals,s.f,s.g,s.phi,s.c,s.memo=m,vals,f,g,phi,c,{}
    def E(s,w): return sum(s.c[r]*sum(prod(S) for S in combinations(w,r)) for r in range(len(w)+1))
    def U(s,i,n,w,u): return sum(g*s.V(n,w[:i]+(w[i]*f/g,)+w[i+1:],u+v) for v,f,g in zip(s.vals,s.f,s.g))
    def V(s,n,w,u):
        if n==0: return s.E(w)*s.phi[u]
        key=(n,tuple(sorted(w)),u)
        if key not in s.memo: s.memo[key]=max(s.U(i,n-1,w,u) for i in range(s.m))
        return s.memo[key]
    def R(s,n,w,u): return s.V(n+1,w,u)-s.U(0,n,w,u)          # regret of the arm with odds w[0]
    def cond(s,u): return sum((f-g)*s.phi[u+v] for v,f,g in zip(s.vals,s.f,s.g))
def problem(plays):
    while True:
        m=random.choice((3,3,4)); vals=random.choice(((0,1),(0,1,2),(-1,0,1))); r=len(vals)
        f=[random.randint(0,4) for _ in vals]; g=[random.randint(1,4) for _ in vals]
        f=[Q(x,sum(f) or 1) for x in f]; g=[Q(x,sum(g)) for x in g]
        if sum(f)!=1: continue
        lo,hi=min(vals)*plays,max(vals)*plays; phi={u:Q(random.randint(0,4)) for u in range(lo,hi+1)}
        P=Problem(m,vals,f,g,phi,[random.randint(0,2) for _ in range(m+1)])
        reach={0}; funds={0}
        for _ in range(plays-1): reach={u+v for u in reach for v in vals}; funds|=reach
        if any(P.c) and f!=g and all(P.cond(u)>=0 for u in funds) and any(P.cond(u)>0 for u in funds): return P
odd=lambda:Q(random.randint(0,6),random.randint(1,3))
N=dict(identity=0,base=0,rule=0,rule_strict=0,mono=0,mono_strict=0,cross=0,cross_strict=0,zero_result=0)
for n in (0,1,2):
    for _ in range({0:1500,1:1200,2:400}[n]):
        P=problem(n+2); m=P.m; w=tuple(odd() for _ in range(m)); a,b,T=w[0],w[1],w[2:]; N['zero_result']+=0 in P.f
        # (1): regret of the arm with odds a and of the arm with odds b, after a play of the other
        left=P.U(1,n+1,w,0)-P.U(0,n+1,w,0)
        right=sum(g*(P.R(n,(a,b*f/g)+T,v)-P.R(n,(b,a*f/g)+T,v)) for v,f,g in zip(P.vals,P.f,P.g))
        assert left==right,'identity (1)'; N['identity']+=1
        if n==0:
            E1=sum(P.c[len(S)+1]*prod(S) for r in range(m-1) for S in combinations(T,r))
            assert P.U(1,0,w,0)-P.U(0,0,w,0)==(b-a)*E1*P.cond(0),'formula (3)'; N['base']+=1
        i=max(range(m),key=lambda j:w[j]); lead=(w[i],)+w[:i]+w[i+1:]
        assert P.R(n,lead,0)==0,'Rule_n'; N['rule']+=1; N['rule_strict']+=P.R(n,w,0)>0
        w2=(a*Q(random.randint(0,3),3),)+tuple(x+random.choice((0,0,odd())) for x in w[1:])
        x,y=P.R(n,w,0),P.R(n,w2,0); assert x<=y,'Mono_n'; N['mono']+=1; N['mono_strict']+=x<y
        while True:
            A,B,A1,B1=(odd() for _ in range(4)); T1=tuple(odd() for _ in range(m-2)); T2=tuple(t+random.choice((0,odd())) for t in T1)
            if A<=B1 and A1<=B and (max(T2)<=B1 or not REQUIRE_T_BELOW_B): break
        d=[P.R(n,(A,B)+t,0)-P.R(n,(B1,A1)+t,0) for t in (T1,T2)]; assert d[0]<=d[1],'Cross_n'; N['cross']+=1; N['cross_strict']+=d[0]<d[1]
assert N['identity']==3100 and N['base']==1500 and min(N['rule_strict'],N['mono_strict'],N['cross_strict'],N['zero_result'])>=300,N
print('steps ok',N)
