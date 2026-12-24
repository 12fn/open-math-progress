"""Search for the layers of a stacked prism, one layer after the other, with a closing condition after one period."""
from math import gcd
import sys
def stack(w,P,limit,swap=False):
    step=w+w%2
    L=P//gcd(P,step)
    if w%2==0 and L%2:L*=2
    sys.setrecursionlimit(max(5000,(w+2)*(L+2)))
    D={i for i in range(1,2*step+1) if P**5%i==0}
    def ok(x,y):return abs(x-y) in D and gcd(x,y)==1
    def rows(t,prev,swap=swap):
        a=t*step
        pos=[list(range(a+1,a+w+1,2)),list(range(a if w%2 else a+2,a+w+1,2))]
        if swap and t in (114,115):
            pos[0].remove(1149 if t==114 else 1151)
            pos[0].append(1151 if t==114 else 1149)
        if t and w%2:pos[1].extend(x for x in (a-2,a-4,a-6) if x not in prev)
        if t==0 and w%2:pos[1].remove(0)
        for r in ((1,-1) if w%2 else (1,)):
            X={j:[x for x in pos[j%2] if not prev or ok(prev[(j+r)%w],x)] for j in range(w)}
            if any(not v for v in X.values()):continue
            A=[0]*w
            def rec(k):
                nonlocal limit
                limit-=1
                if limit<0:return
                if k==w:
                    yield tuple(A),r
                    return
                j=min((j for j in X if not A[j]),key=lambda j:len(X[j])-2*bool(A[j-1])-2*bool(A[(j+1)%w]))
                for x in X[j]:
                    if x in A or any(y and not ok(y,x) for y in (A[j-1],A[(j+1)%w])):continue
                    A[j]=x
                    yield from rec(k+1)
                    A[j]=0
            yield from rec(0)
    exitrow=[]
    seen=set()
    def dfs(t,prev):
        nonlocal deepest
        deepest=max(deepest,t)
        if (t,prev) in seen:return
        seen.add((t,prev))
        if swap and t==114:
            # Require an exit using the unmodified odd list.
            swaprow=next(rows(t,prev,False),None)
            if not swaprow:return
        if t==L:
            for r in (1,-1):
                if all(ok(prev[(j+r)%w],x+step*L) for j,x in enumerate(start)):
                    return [(start,r)]
            return
        for y,r in rows(t,prev):
            a=dfs(t+1,y)
            if a is not None:
                if swap and t==114:exitrow.append(swaprow)
                a.append((y,r))
                return a
            if limit<0:return
    deepest=0
    for start,_ in rows(0,None):
        seen.clear()
        z=dfs(1,start)
        if z:return z[::-1][-1:]+z[::-1][:-1]+exitrow
        if limit<0:break
    print(deepest,limit,end=" ")
