"""Seek compatible independent sets for two parity forms."""
from itertools import combinations

def rule(g,k):
    n=len(g)
    independent=[]
    for p in combinations(range(n),k):
        P=sum(1<<i for i in p)
        if not any(g[i]&P for i in p):
            independent.append(P)
    if not independent:return None
    for m in (k+2,k+1):
        for q in combinations(range(n),m):
            Q=sum(1<<i for i in q)
            S={g[i]&Q for i in q}-{0}
            if not 2<=len(S)<=3:continue
            s,t=sorted(S)[:2]
            if len(S)==3 and s^t not in S:continue
            for P in independent:
                if not P&(s|t):return s,t,P,Q
