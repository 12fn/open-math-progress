"""Check exact witnesses from scratch, using only integer arithmetic."""
from math import gcd
from itertools import permutations
from pathlib import Path

def inverse(a, n):
    r = pow(a, -1, n)
    return min(r, n-r)

def sums(p, k):
    # Literal sums including wraparound.
    pp = p+p
    return [sum(pp[i:i+k]) for i in range(len(p))]

def disc2(p, k):
    n = len(p)
    assert sorted(p) == list(range(1,n+1))
    return max(abs(2*v-k*(n+1)) for v in sums(p,k))

def round2(a,b,n):
    z=(a+b-1)//b
    return z+int((z+n)%2==0)

def check(d,t):
    n=len(d)
    x=sums(d,t)
    assert sorted(x)==list(range(1-n,n,2))
    assert all((v+n)%2==1 for v in d)
    k=inverse(t,n)
    b=inverse(n,k)
    assert abs(t*k-b*n)==1
    lo=round2(n-1,t,n)
    assert lo==round2(k,b,n)
    p=[(x[(i*t)%n]+n+1)//2 for i in range(n)]
    assert disc2(p,k)==disc2(p,n-k)==max(map(abs,d))
    return max(map(abs,d))-lo,p

def lift(d,t):
    n=len(d)
    for sign in [1,-1]:
        j=sums(d,t).index(sign*(n-1))
        d=d[j:]+d[:j]
        P=d[:t]
        d=P+[a+4*sign for a in P]+[P[0]+2*sign]+P[1:]+d[t:]
    return d

def seeds():
    expected={(n,t) for t in range(2,17) for n in range(2*t+1,6*t+1)
              if gcd(n,t)==1}
    loose=set()
    odd=even=0
    for line in Path(__file__).with_name('seeds.txt').read_text().splitlines():
        n,t,*d=map(int,line.split())
        assert len(d)==n
        expected.remove((n,t))
        if n%2:odd+=1
        else:even+=1
        gap,p=check(d,t)
        assert gap in (0,2)
        if gap:
            loose.add((n,t))
            print('n,k,t,2*disc', n,inverse(t,n),t,disc2(p,inverse(t,n)))
            print(*p)
        for _ in range(2):
            d=lift(d,t)
            assert check(d,t)[0]==gap
    assert not expected and loose=={(30,11),(34,13),(36,13)}
    print('all seeds checked and lifted twice. odd',odd,'even',even)

def folded(n,k):
    K=k if k%2==0 else n-k
    t=inverse(K,n)
    s=inverse(n,K)
    h=K//2
    F=list(range(1,n+1,2))+list(range(n-1,0,-2))
    signs=[(-1)**(j*s//h) for j in range(K)]
    M=max(map(abs,sums(signs,h)))
    for step in (t,-t):
        p=[F[(i*step)%n] for i in range(n)]
        assert disc2(p,k)==2*M
    assert round2(k,inverse(n,k),n)==2*((h+s-1)//s)
    assert (M==(h+s-1)//s)==(h%s<=1)
    return M

def small():
    pairs=0
    for n in range(5,10):
        for k in range(2,(n-1)//2+1):
            if gcd(n,k)!=1:continue
            actual=min(disc2([1]+list(p),k) for p in permutations(range(2,n+1)))
            assert actual==round2(k,inverse(n,k),n)
            pairs+=1
    print('all permutations up to rotation, coprime reduced pairs through 9',pairs)

if __name__=='__main__':
    assert __debug__
    seeds()
    small()
    count=0
    for n in range(5,202,2):
        for k in range(2,n//2+1):
            if gcd(n,k)==1:
                folded(n,k)
                count+=1
    print('folded pairs through 201',count)
    for args in [(19,8),(23,10),(2171,402),(507,127),(2017,402)]:
        print(*args,'folded discrepancy',folded(*args))
