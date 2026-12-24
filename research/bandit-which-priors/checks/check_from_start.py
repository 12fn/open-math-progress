"""(a) a counterexample with total weight 12, enumerating all history-dependent strategies; (b) Theorem A.3 seen at finite n: for each strictly positive prior
with weights in {1,2} violating (M), up to relabelling, the least n with a goal k where the rule STARTED FROM W fails, win chances 1/2 and 1/3.
No arguments. The least (n,k) and the exact ratio (value of the rule)/(best value) are compared with the recorded ones for all 8 classes."""
import sys,itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv)!=1: sys.exit("usage: check_from_start.py (no arguments)")
from fractions import Fraction as F
from functools import lru_cache
# (a) goal one win: only the order of arms after losses matters, so a strategy is a sequence of 3 arms.
W={(1,):1,(2,):1,(3,):1,(1,2):1,(1,3):3,(2,3):3,():1,(1,2,3):1}; tot=sum(W.values()); assert tot==12
def win(seq): return sum(F(w,tot)*(1-F(1,2)**sum(i in K for i in seq)) for K,w in W.items())
allv={q:win(q) for q in itertools.product((1,2,3),repeat=3)}; best=max(allv.values())
def rule():  # all rule sequences
    out=[]
    def go(q):
        if len(q)==3: out.append(q); return
        p={i:sum(w*F(1,2)**sum(j in K for j in q) for K,w in W.items() if i in K) for i in (1,2,3)}
        for i in p:
            if p[i]==max(p.values()): go(q+(i,))
    go(()); return out
rs=rule(); vals={q:allv[q] for q in rs}
print("best",best,[q for q in allv if allv[q]==best]); print("rule",vals); assert best==F(61,96)==max(vals.values()) and min(vals.values())==F(5,8)
# (b)
EXPECT={(1,1,1,1,1,2,2,1):(9,1,F(99928637,99930077)),(1,1,1,1,2,1,2,1):(13,4,F(56521035293,56521055201)),
 (1,1,1,2,2,1,2,1):(11,3,F(240556705,240557857)),(1,1,2,1,2,1,1,1):(11,3,F(361180979,361181715)),(1,1,2,1,2,2,1,1):(9,3,F(44430331,44430876)),
 (1,1,2,2,2,2,1,1):(2,1,F(285,286)),(1,1,2,2,2,2,2,1):(9,2,F(61734793,61735513)),(1,2,2,1,2,2,2,1):(3,1,F(2247,2249))}
from check_rule import M
A,B,D=3,2,6
def least(W,NM):
    for n in range(2,NM+1):
        # backward induction on counts (s_i wins, l_i losses)
        for k in range(1,n+1):
            @lru_cache(None)
            def V(st,left):
                w=[W[K] for K in range(8)]
                for K in range(8):
                    for i in range(3): p=A if K>>i&1 else B; w[K]*=p**st[2*i]*(D-p)**st[2*i+1]
                wins=st[0]+st[2]+st[4]
                if left==0: t=sum(w)*(wins>=k); return t,t
                if wins>=k: t=sum(w)*D**left; return t,t
                if wins+left<k: return 0,0
                p=[sum(w[K] for K in range(8) if K>>i&1) for i in range(3)]; c=[]
                for i in range(3):
                    x=V(st[:2*i]+(st[2*i]+1,)+st[2*i+1:],left-1); y=V(st[:2*i+1]+(st[2*i+1]+1,)+st[2*i+2:],left-1); c.append((x[0]+y[0],x[1]+y[1]))
                return max(z[0] for z in c),min(c[i][1] for i in range(3) if p[i]==max(p))
            o,r=V((0,)*6,n)
            if r<o: return n,k,F(r,o)
    return None
seen=set(); NM=17; res={}
for w in itertools.product((1,2),repeat=6):
    Wt=[1,w[0],w[1],w[2],w[3],w[4],w[5],1]
    if M(Wt): continue
    key=min(tuple(Wt[sum(1<<q[i] for i in range(3) if K>>i&1)] for K in range(8)) for q in itertools.permutations(range(3)))
    if key in seen: continue
    seen.add(key); r=least(list(key),NM); res[key]=r; print(key,"least (n,k), ratio rule/best:",r and (r[0],r[1],str(r[2]) if len(str(r[2]))<40 else float(r[2])))
print(sum(r is not None for r in res.values()),"of",len(res),"fail from W itself within n <=",NM)
assert res==EXPECT,"the recorded (n,k,ratio) differ"; print("pass")
