# parity proof, step by step, on all fixed words from my own generator for n<=8
import sys
def gen(n):
    c=[0]*(n+1);w=[]
    def rec():
        if len(w)==2*n: yield tuple(w);return
        for x in range(1,n+1):
            if c[x]==2: continue
            if any(w[i]>w[j]>x for j in range(len(w)) for i in range(j)): continue
            if c[x]==1:
                p=w.index(x)
                if set(w[:p])&set(w[p+1:]): continue
            w.append(x);c[x]+=1
            yield from rec()
            w.pop();c[x]-=1
    return rec()
allw={n:set(gen(n)) for n in range(0,8)}
for n in range(1,8):
    F={w for w in allw[n] if tuple(n+1-x for x in reversed(w))==w}; m=n//2; un=0
    for w in F:
        if n%2==0:
            h=w[:n]; assert all(h.count(x) in(0,2) for x in h); assert (m in h)!=(m+1 in h)
            v=tuple({m:m+1,m+1:m}.get(x,x) for x in w)
        else:
            p=m+1;i=w.index(p);j=2*n-1-i;A,B,C=w[:i],w[i+1:j],w[j+1:]
            assert all(x<p for x in A) and all(x>p for x in C) and all(B.count(x)==2 for x in B)
            lo=[x for x in B if x<p];hi=[x for x in B if x>p]
            assert lo==sorted(lo) and hi==sorted(hi) and len(lo)==len(hi)
            if not B: un+=1; assert A in allw[m]; continue
            L=iter(lo);H=iter(hi)
            v=A+(p,)+tuple(next(H) if x<p else next(L) for x in B)+(p,)+C
        assert v in F and v!=w
    if n%2: assert un==len(allw[m])
    print(n,len(allw[n]),'fixed',len(F),'unpaired',un)
