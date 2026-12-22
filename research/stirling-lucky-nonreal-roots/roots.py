"""Sturm count with primitive integer remainders, low coefficients first."""
from math import comb, factorial, gcd, prod
from pathlib import Path


def sturm(p):
    chain = [p]
    if len(p)>1:
        chain.append([j*p[j] for j in range(1, len(p))])
    while len(chain[-1])>1:
        r, d = chain[-2:]
        while len(r)>=len(d):
            b = r[-1] if d[-1]>0 else -r[-1]
            v = [0]*(len(r)-len(d)) + d
            r = [abs(d[-1])*x-b*y for x,y in zip(r,v)]
            while r and not r[-1]:
                r.pop()
        assert r, 'multiple root'
        h = gcd(*r)
        chain.append([-a//h for a in r])
    def changes(sign):
        seq = [f[-1]*sign**(len(f)-1) for f in chain]
        return sum(x*y<0 for x,y in zip(seq,seq[1:]))
    return changes(-1), changes(1)


def witness(p):
    a,b,c = (sum(prod(range(j-k+1,j+1))*p[j]*(-32)**(j-k)
                 for j in range(k,len(p))) for k in (0,1,2))
    assert a*c>b*b
    print('P, derivatives, difference', a,b,c,b*b-a*c)


if __name__=='__main__':
    print('n mode V(-inf) V(+inf) nonreal')
    for n,line in enumerate(Path('rows.txt').read_text().splitlines(),1):
        size,*a = map(int,line.split())
        assert size==n==len(a) and min(a)>0
        assert sum(a)==prod(range(1,2*n,2))
        assert a[0]==factorial(n-1) and a[-1]==comb(2*n,n)//(n+1)
        assert all(y*y>x*z for x,y,z in zip(a,a[1:],a[2:]))
        left,right = sturm(a)
        missing = n-1-left+right
        assert missing%2==0 and (missing==0)==(n<15)
        print(n, a.index(max(a))+1,left,right,missing)
        if n==15:
            witness(a)
    assert n>=15
