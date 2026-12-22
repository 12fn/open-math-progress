"""Small independent checks on the hand computations in LOOPS.md."""
from math import gcd

def loop(n,a):
    up=list(range(0,3*a,3))+list(range(3*a,n,2))
    res=up+sorted(set(range(n))-set(up),reverse=True)
    assert sorted(res)==list(range(n))
    return res

def maxima(n,t):
    d,c=divmod(n,2*t)
    if c>=d*t:return False
    p=loop(n,c)
    h=[]
    for r in range(t):
        E=0 if c%2 else -(-1)**r
        F=sum(1 for i in range(-c,0,2) if i%t==r)
        h.append(-2*d+E-2*F+2*(r==t-1))
    for i in range(n):
        step=(2+(i<c)-(i==d*t-1) if i<d*t
              else -2+int(i>=2*d*t-c and (i+c)%2==0)+(i==n-1))
        assert p[(i+1)%n]-p[i]==step
        h.append(h[i]+2*step)
    assert h[n:]==h[:t]
    assert all(sum(h[i:i+t])==2*p[i]-n+1 for i in range(n))
    k=pow(t,-1,n)
    k=min(k,n-k)
    pi=[p[i*t%n] for i in range(n)]
    assert max(abs(2*sum((pi+pi)[i:i+k])-k*(n-1)) for i in range(n))==max(map(abs,h))
    top=max(map(abs,h))
    assert top<=2*d+(3 if n%2==0 else 2 if c<t else 4)
    b=pow(n,-1,k)
    b=min(b,k-b)
    B2=-(-k//b)              # twice the rounded lower bound B
    B2+=(B2+n+1)%2           # even for odd n, odd for even n
    if n%2:
        assert B2==2*d+2*(c>1)
        if c==1:
            assert k==2*d and n==t*k+1 and top==B2+2
        elif c<t:
            assert top==B2
        else:
            assert top<=B2+2
    else:
        assert B2==2*d+(1 if c<=t+1 else 3)
        assert top<=B2+2
        if c>t+1:
            assert top==B2
    return True

def both(k,t,sign):
    n=k*t+sign
    if n<=2*k:return False
    p=loop(n,t)
    l=(k-3)//2
    u=(l+1)*t
    S=[2*sum(p[(i+j*t)%n] for j in range(k))-k*(n-1) for i in range(n)]
    for r in (range(1,t+1) if sign==1 else range(t)):
        e=r%2+(t-r)%2
        if sign==1:
            assert S[r]==2*l+4-e and S[u+r]==S[r]-2*k
        else:
            assert S[r]==-2*l-2-e+2*(r==t-1)
            j=u+r if r<t-1 else u-1
            assert S[j]==S[r]+2*k-4*(r==t-1)
    assert max(map(abs,S))==k+(n%2)
    return True

print('inverse step cases',sum(maxima(n,t) for n in range(5,152)
      for t in range(2,(n+1)//2) if gcd(n,t)==1))
print('residue cases',sum(both(k,t,s) for k in range(5,32,2)
      for t in range(2,20) for s in [1,-1]))
