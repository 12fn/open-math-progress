# Independent brute-force cross-check: explicit enumeration of solutions, plain backtracking.
import itertools, sys
from schur_search import colourable, P
def sols_ending(l,k,y,mode):
    # all multisets of k positive ints < y summing to y, with distinct count condition
    out=[]
    def rec(start,rem,cnt,acc):
        if cnt==k:
            if rem==0:
                d=len(set(acc))
                if (mode=='exact' and d==l) or (mode=='atleast' and d>=l) or (mode=='literal' and d>=l-1):
                    out.append(tuple(sorted(set(acc))))
            return
        for v in range(start, rem//(k-cnt)+1):
            rec(v,rem-v,cnt+1,acc+[v])
    rec(1,y,0,[])
    return list(set(out))
def brute(l,k,n,mode):
    S=[sols_ending(l,k,y,mode) for y in range(n+1)]
    col=[0]*(n+1)
    def bt(y):
        if y>n: return True
        for c in (1,2):
            if y==1 and c==2: continue
            if any(all(col[v]==c for v in s) for s in S[y]): continue
            col[y]=c
            if bt(y+1): return True
        col[y]=0
        return False
    return bt(1)
cases=[(1,3,'exact',30),(1,3,'atleast',11),(1,3,'atleast',10),(2,3,'exact',15),(2,3,'exact',14),
       (3,3,'exact',24),(3,3,'exact',23),(3,3,'atleast',24),(3,4,'exact',35),(3,4,'atleast',34),
       (4,4,'exact',52),(4,4,'exact',51),(4,4,'atleast',52),(3,3,'literal',24),(3,4,'literal',24),(3,4,'literal',23),(4,4,'literal',40)]
for l,k,mode,n in cases:
    a=brute(l,k,n,mode); b=colourable(l,k,n,mode)[0]
    print(l,k,mode,n,'brute',a,'solver',b,'OK' if a==b else 'MISMATCH',flush=True)
