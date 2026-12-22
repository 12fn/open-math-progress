"""Referee's own exact solver. No bins, no Lemma 6, no sorted ranks.
A profile U is accepted iff there are prices p,q>0, p+q=n, and a nonnegative
allocation clearing both unit chores with every bundle earning exactly 1 and every
bundle satisfying the minimum-cost-per-unit-earned condition (Definition 4 / LP duality).
Supports: each agent eats only a, only b, or both. Ties in ratios allowed.
Mixed agents force p/q = a_i/b_i.  With no mixed agent, clearing forces p = #A.
"""
from fractions import Fraction as F
from itertools import product, combinations

def equilibria(rows):
    n=len(rows); out={}
    for lab in product('AB2',repeat=n):
        na,nb,mix=lab.count('A'),lab.count('B'),[i for i in range(n) if lab[i]=='2']
        if mix:
            a,b=rows[mix[0]]
            p=F(n)*a/(a+b)
            if any(rows[i][0]*b!=rows[i][1]*a for i in mix): continue
        else: p=F(na)
        q=n-p
        if p<=0 or q<=0: continue
        rest=p-na                       # chore-a money left for the mixed agents
        if mix:
            if not 0<rest<len(mix): continue   # strictly inside (0,1) each
            w=rest/len(mix)
        elif rest!=0: continue
        U=[];ok=True; sx=sy=F(0)
        for i,(a,b) in enumerate(rows):
            x,y={'A':(1/p,F(0)),'B':(F(0),1/q)}.get(lab[i]) or (w/p,(1-w)/q)
            d=a*x+b*y; best=min(a/p,b/q)      # dual bound: cost >= best*earnings
            if d!=best or p*x+q*y!=1: ok=False;break
            sx+=x;sy+=y;U.append(d)
        if ok:
            assert sx==sy==1
            out.setdefault(tuple(U),set()).add(p)
    return out
