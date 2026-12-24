"""First program: exact dynamic programming, integers only. No output of its own; the check_*.py programs import solve().
A state is the number of times each result came from each arm. A hypothesis is a set of special arms (bit mask) with an integer weight.
Laws f (special arms) and g (the others) are integer vectors with a common total D. Values are scaled by D^n.
solve() returns the best value and the value of the rule: play an arm with the largest (sgn=1) or smallest (sgn=-1)
posterior weight of being special; every tied arm is tried and the worst is kept. stop=True lets the player stop at any time."""
import sys
from math import prod
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from functools import lru_cache
def solve(m,n,vals,f,g,phi,hyps,sgn,stop=False):
    r=len(vals); D=sum(f); assert sum(g)==D and all(x>=0 for x in f+g)
    P=lambda law,c:prod(law[x]**c[x] for x in range(r))
    PF=lru_cache(None)(lambda c:P(f,c)); PG=lru_cache(None)(lambda c:P(g,c))
    def weights(st):
        out=[]
        for mask,w in hyps:
            for i in range(m): w*= PF(st[i]) if mask>>i&1 else PG(st[i])
            out.append(w)
        return out
    def u(st): return sum(vals[x]*c[x] for c in st for x in range(r))
    def step(st,i,x):
        c=list(st[i]); c[x]+=1; return st[:i]+(tuple(c),)+st[i+1:]
    @lru_cache(None)
    def V(st,left,gr):
        W=weights(st)
        if left==0: return sum(W)*phi(u(st))
        if sum(W)==0: return 0
        arms=range(m)
        if gr:
            q=[sgn*sum(w for (mask,_),w in zip(hyps,W) if mask>>i&1) for i in arms]; arms=[i for i in arms if q[i]==max(q)]
        c=[sum(V(step(st,i,x),left-1,gr) for x in range(r)) for i in arms]
        b=min(c) if gr else max(c)
        if stop: b=max(b, D**left*sum(W)*phi(u(st)))
        return b
    s0=tuple((0,)*r for _ in range(m))
    return V(s0,n,False),V(s0,n,True)
