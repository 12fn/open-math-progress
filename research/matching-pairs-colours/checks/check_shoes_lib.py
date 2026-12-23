"""Float version of the exact alternating (left,right,left,...) chain: D(p,p)."""
import numpy as np
def altf(p):
    n=len(p);memo={}
    def f(L,R):                                      # left side moves next; masks disjoint; swapping sides = swapping masks
        if (L,R) in memo: return memo[L,R]
        pl=sum(p[i] for i in range(n) if L>>i&1);pr=sum(p[i] for i in range(n) if R>>i&1)
        def step(A,B):
            v=np.zeros(n)
            for i in range(n):
                if B>>i&1: v[i]+=p[i]
                elif not A>>i&1: v+=p[i]*f(B,A|1<<i)
            return v
        a,b=step(L,R),step(R,L);d=1-pl*pr
        memo[L,R]=(a+pl*b)/d;memo[R,L]=(b+pr*a)/d if (R,L) not in memo else memo[R,L]
        return memo[L,R]
    y=f(0,0);X=p**2/(p**2).sum();return abs(X-y).sum()/2
