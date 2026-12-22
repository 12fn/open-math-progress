"""Supplementary checks on the two-parameter locus in symmetry.md."""
import verify as v
from math import isqrt

def distinct(f):
    assert len(f)-1 < v.P and f[-1]
    g = [i*f[i]%v.P for i in range(1,len(f))]
    return len(f)-v.gcd_length(f,g)

def test(n,p):
    w = next(a for a in range(2,p)
             if pow(a,n,p)==1 and all(pow(a,i,p)!=1 for i in range(1,n)))
    v.a = [pow(w,i,p) for i in range(n)]
    v.b = [pow(w,-i,p) for i in range(n)]
    v.r,v.t = [37]*n,[86]*n
    d = 2**(n+1)
    *ends,R = [v.interp(col) for col in zip(*(v.sample(n,x) for x in range(d+1)))]
    k = n+1
    assert R[:k]==[0]*k and R[-k:]==[0]*k
    h = R[k:-k]
    assert h[0] and h[-1] and all(v.coprime(g,h) for g in ends)
    A,B = 1-w,1-v.b[1]
    E = v.interp([v.res(h,(A*37%p,(A*B+37-s)%p,B%p)) for s in range(len(h))])
    assert E[-1]
    dx,ds = distinct(h),distinct(E)
    assert dx==ds==(12 if n==4 else d-2*k)
    print('n',n,'omega',w,'order',k,'torus length',len(h)-1,
          'distinct z1',dx,'distinct s',ds,flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    v.P = p = 65521
    v.basis.cache_clear()
    assert all(p % q for q in range(2,isqrt(p)+1))
    print('characteristic',p)
    for n in range(3,9):
        test(n,p)
    print('PASS')
