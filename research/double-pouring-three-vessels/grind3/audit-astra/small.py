"""No prefix, parity or witness assumptions in either reachability algorithm."""
import collections
import random

def children(t):
    for i in range(3):
        x,y=sorted([t[i-1],t[i-2]])
        yield tuple(sorted((2*x,y-x,t[i])))

def reaches_zero(t,N):
    now={tuple(sorted(t))}
    for _ in range(N):
        now={b for s in now for b in children(s)}
    return any(s[0]==0 for s in now)  # a zero can be retained indefinitely

def distances(n):
    # Reverse all possible choices of doubled entry and donor.
    d={(0,b,n-b):0 for b in range(n//2+1)}
    todo=collections.deque(d)
    while todo:
        t=todo.popleft()
        for i,v in enumerate(t):
            if v%2:continue
            for offset in (1,2):
                s=tuple(sorted((v//2,t[i-offset]+v//2,t[(i+offset)%3])))
                if s not in d:
                    d[s]=d[t]+1
                    todo.append(s)
    return d

def residual(n,M):
    return n%2==0 and any((n-2**(M-i))%2**(i+1)==0 and
                           n-2**(M-i)<6*2**M for i in range(2,M,4))

def main():
    nums=collections.Counter()
    rng=random.Random(123456)
    # Check entire finite maxima through N=8 inside this box.
    maxima=[0]*9
    for n in range(1,721):
        d=distances(n)
        # Direct Bellman check on ALL sorted triples.
        for a in range(n//3+1):
            for b in range(a,(n-a)//2+1):
                t=(a,b,n-a-b)
                actual=d.get(t,float('inf'))
                assert actual==(0 if not a else 1+min(d.get(s,float('inf')) for s in children(t)))
                nums['states']+=1
        assert len(d)==sum((n-a)//2-a+1 for a in range(n//3+1))
        N=max(d.values())
        for budget in range(max(1,N),9):
            maxima[budget]=n
        for M in range(8):
            if 5*2**M<n and 5*n<28*2**M:
                assert N>M+1
                b=2*n//5
                assert (d[(1,b,n-1-b)]<=M+1)==residual(n,M)
                nums['band']+=1
                nums['residual']+=int(residual(n,M))
        if n>2 and n%10==0:
            for t in rng.sample(list(d),min(6,len(d))):
                assert reaches_zero(t,min(8,d[t]))==(d[t]<=8)
                if d[t]:assert not reaches_zero(t,min(8,d[t]-1))
                nums['forward']+=1
    assert maxima[1:]==[5<<i for i in range(8)]
    print('Largest fully pourable sums in [1,720] for N = 1..8',maxima[1:])
    print(dict(nums))
if __name__=='__main__':main()
