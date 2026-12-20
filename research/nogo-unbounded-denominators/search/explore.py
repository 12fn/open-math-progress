from functools import cache
from fractions import Fraction as F
from itertools import product
def path(s): return tuple(sorted(s.split()))
@cache
def opts(g,p):
    if type(g)==F:
        if g.denominator>1 or g*p>0: return [g-F(p,g.denominator)]
        return []
    return sorted({path(' '.join(g[:i]+g[i+1:]+(s[:max(j-1,0)],s[j+2:]))) for i,s in enumerate(g) for j,c in enumerate(s) if c=='?LR'[p]})
@cache
def ge(g,h):
    if type(g)==type(h)==F: return g>=h
    return all(not ge(h,x) for x in opts(g,-1)) and all(not ge(x,g) for x in opts(h,1))
def val(g):
    x=F(0)
    for i in range(50):
        a,b=ge(g,x),ge(x,g)
        if a and b:return x
        if not a and not b:return
        s=1 if a else -1
        x+=F(s,(1 if x*s>=0 and x.denominator==1 else x.denominator*2))
for n in range(1,14):
    d=1;ex=[]
    for r in product('LR',repeat=n-1):
        s='L'+''.join(r);x=val((s,))
        if x is not None and x.denominator>=d:
            if x.denominator>d: ex=[];d=x.denominator
            ex.append((s,str(x)))
    print(n,d,len(ex),ex[:10],flush=True)
