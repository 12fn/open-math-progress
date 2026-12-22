# referee: raw words by filtering definition, raw parking; and letter-by-letter count DP
import itertools,sys
from collections import Counter,defaultdict
from math import factorial,comb
def words(n):  # recursive left to right, straight from the definition
    out=[]
    def rec(w,c,op):
        if len(w)==2*n: out.append(tuple(w));return
        for a in range(1,n+1):
            if c[a]==2: continue
            if any(o>a for o in op): continue   # writing a smaller letter inside an open pair o..o forbidden
            c[a]+=1;w.append(a)
            if c[a]==1: rec(w,c,op|{a})
            else: rec(w,c,op-{a})
            w.pop();c[a]-=1
    rec([],[0]*(n+1),frozenset()); return out
def park(w,n):
    occ=set();l=0
    for a in w:
        s=a
        while s in occ:s+=1
        assert s<=2*n
        occ.add(s); l+= s==a
    return l
for n in range(1,8):
    W=words(n)
    if n<=4: # definition by filtering all multiset permutations
        S=set(p for p in itertools.permutations(sorted(list(range(1,n+1))*2)) if all(min(p[i:len(p)-p[::-1].index(p[i])]) >=p[i] for i in range(2*n))) if n<=4 else None
        assert S==set(W)
    c=Counter(park(w,n) for w in W); print('raw',n,[c[i] for i in range(n+1)],'n-1!',c[1]==factorial(n-1),'Cat',c[n]==comb(2*n,n)//(n+1))
def ternary(n):
    lay={(0,)*n:[1]+[0]*n}
    for L in range(2*n):
        new={}
        for c,p in lay.items():
            e=0;vac=[]
            for x in c:
                t=e+x; vac.append(t==0); e=max(0,t-1)
            op=[i for i in range(n) if c[i]==1]; top=op[-1] if op else -1
            mv=[i for i in range(top+1,n) if c[i]==0]+([top] if op else [])
            for i in mv:
                d=c[:i]+(c[i]+1,)+c[i+1:]
                q=new.setdefault(d,[0]*(n+1))
                if vac[i]:
                    for k in range(n): q[k+1]+=p[k]
                else:
                    for k in range(n+1): q[k]+=p[k]
        lay=new
    (r,)=lay.values(); return r
for n in range(1,12): print('tern',n,*ternary(n))
