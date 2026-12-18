import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def Mof(n):
    M=0
    while 5*2**(M+1)<n: M+=1
    return M
@lru_cache(maxsize=None)
def unsafe(s,D):
    # returns None if D-safe else shortest-ish killing path (tuple of states)
    a,b,c=s
    if a==0 or a==b or b==c: return (s,)
    if D==0: return None
    best=None
    for (i,j) in ((0,1),(0,2),(1,2)):
        t=list(s); t[j]-=t[i]; t[i]*=2; t=tuple(sorted(t))
        r=unsafe(t,D-1)
        if r is not None and (best is None or len(r)<len(best)): best=r
    return None if best is None else (s,)+best
if __name__=="__main__":
    n=int(sys.argv[1]); M=Mof(n)
    for arg in sys.argv[2:]:
        a,P=map(int,arg.split(','))
        s=tuple(sorted((a,P,n-a-P)))
        r=unsafe(s,M)
        print(n,M,s,"SAFE" if r is None else ("killed in %d: "%(len(r)-1))+" ".join(map(str,r)))
