from math import comb
from functools import cache
import sys, json
@cache
def clique(p,t):
    if t:
        return clique(p,t-1)+clique(p+1,t-1)
    if p<2:
        return 1-p
    return (p-1)*clique(p-2,0)

def compute(n):
    # coefficient size bound via partner encoding
    shift=n*(n+1)//2*(2*n-1).bit_length()
    @cache
    def dp(seq):
        if not seq:
            return 1
        p=seq[-1]
        def visit(i,done,t,m):
            if i==len(seq)-1:
                return dp(done)*m*(clique(p,t)+(clique(p+1,t)<<shift))
            j=i+1
            while j<len(seq)-1 and seq[j]==seq[i]:
                j+=1
            a=seq[i]
            return sum(visit(j,done+(a,)*(j-i-s)+(a+1,)*s,t+j-i-s,m*comb(j-i,s)) for s in range(j-i+1))
        return visit(0,(),0,1)
    b=dp((0,)*n)
    print(n,dp.cache_info(),flush=True,file=sys.stderr)
    dp.cache_clear()
    out=[]
    for k in range(n+1):
        b,t=divmod(b,1<<shift)
        x,r=divmod(t,comb(n,k))
        assert r==0 and x>0
        out.append(x)
    assert b==0
    assert all(y*y>x*z for x,y,z in zip(out,out[1:],out[2:]))
    assert (n-1)*out[1]*out[-2] <= n*out[0]*out[-1]
    return out
if __name__=='__main__':
    print(json.dumps({str(n-1):compute(n) for n in range(3,20)},indent=2))
