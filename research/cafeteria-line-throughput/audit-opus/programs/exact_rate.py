from fractions import Fraction as F
import itertools
def trans(s,k):
    h=(s>>k)<<k; return ((s&~(h&-h))|1<<k)>>1, 0 if h else 1
def lam(p):
    M=len(p);n=1<<(M-1)
    A=[[F(0)]*(n+1) for _ in range(n)]
    for s in range(n):
        A[s][s]-=1
        for k in range(M): A[trans(s,k)[0]][s]+=p[k]
    A[n-1]=[F(1)]*(n+1)
    for c in range(n):
        i=next(i for i in range(c,n) if A[i][c]!=0);A[c],A[i]=A[i],A[c]
        iv=1/A[c][c];A[c]=[x*iv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c];A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    pi=[A[i][n] for i in range(n)]
    assert min(pi)>=0
    return 1/sum(pi[s]*p[k]*trans(s,k)[1] for s in range(n) for k in range(M))
if __name__=="__main__":
    assert lam([F(1,3)]*3)==F(81,53)
    print("equal 4:",float(lam([F(1,4)]*4)),"paper 1.67498160")
    for n in range(4,41):
        V={}
        for a in range(0,n):
            for b in range(0,n-a):
                for c in range(0,n-a-b):
                    if a+b+c<=n//2+1: V[a,b,c]=None
        ks=list(V);best=None
        def L(t):
            if V[t] is None:V[t]=lam([F(t[0],n),F(n-sum(t),n),F(t[1],n),F(t[2],n)])
            return V[t]
        for t in ks:
            for d in itertools.product(range(-2,3),repeat=3):
                if d<=(0,0,0):continue
                u=tuple(x+y for x,y in zip(t,d));w=tuple(x-y for x,y in zip(t,d))
                if u in V and w in V:
                    g=min(L(u),L(w))-L(t)
                    if g>0 and (best is None or (g>best[0])):best=(g,w,t,u)
        if best:
            g,w,t,u=best;print("n",n,"pts",w,t,u,L(w),L(t),L(u),float(g),flush=True)
            if min(w+u)>0:break
        if n>14 and best:break
