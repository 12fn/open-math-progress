import sys
from functools import lru_cache
def safe(s,M):
    # True iff no state with two equal entries reachable within <= M steps (so d >= M+2)
    seen={}
    def rec(st,k):
        st=tuple(sorted(st))
        if st[0]==st[1] or st[1]==st[2]: return False
        if k==0: return True
        key=st
        if seen.get(key,-1)>=k: return True
        a,b,c=st
        for t in ((2*a,b-a,c),(2*a,b,c-a),(a,2*b,c-b)):
            if not rec(t,k-1): return False
        seen[key]=k
        return True
    return rec(s,M)
def options(g):
    # shapes (x=2^g; v1, v2) in units q/5 where q=n/2^g ; returns list of (v1,v2) numerators over 5*2^g of n
    S=[(2,3)]
    for i in range(g):
        T=[]
        for (a,b) in S:
            T.append((a,a+2*b)); T.append((b,b+2*a))
        S=T
    return S
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for n in range(lo,hi+1,2):
        M=0
        while 5*2**(M+1)<n: M+=1
        U=2**M
        if n>=6.25*U: continue
        e=0
        while n%(2**(e+1))==0: e+=1
        res=[]
        for g in range(1,e+1):
            for (a,b) in options(g):
                f=a/(a+b)
                b0=round(f*n)
                offs=[]
                for off in range(-6,7):
                    bb=b0+off
                    if bb%2==0: continue
                    c=n-2**g-bb
                    if c<=0 or bb<=0: continue
                    if safe((2**g,bb,c),M): offs.append(off)
                if offs: res.append((g,(a,b),offs))
        print(n,'e',e,'lam',round(n/(5*U),3),res if res else 'NONE')
