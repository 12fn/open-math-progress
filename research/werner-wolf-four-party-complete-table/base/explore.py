"""Generator helpers for the four three-site reductions, ascending powers."""
from itertools import zip_longest
from math import gcd
from fractions import Fraction as F


def diff(a):
    return [i*v for i,v in enumerate(a)][1:]


def add(a,b):
    return [u+v for u,v in zip_longest(a,b,fillvalue=0)]


def mul(a,*args):
    for b in args:
        c=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                c[i+j]+=u*v
        a=c
    return a


def sub(a,b):
    return add(a,[-v for v in b])


def val(a,x):
    r=0
    for v in reversed(a):
        r=r*x+v
    return r


def reduce_row(n):
    # Sum f(j) times products of (1 + sign_i z_i), specializing the
    # three equal coordinates. In 319 multiply by wt to clear reciprocals.
    A,B=[0]*4,[0]*4
    for j in range(16):
        a,b,c,d=[1-2*((j>>i)&1) for i in range(4)]
        f=1-2*((n>>j)&1)
        if n==319:
            triple=mul([f],[1,b],[1,c],[-d,1])
            last=[-a,1]
        else:
            triple=mul([f],[1,a],[1,b],[1,c])
            last=[1,d]
        A=add(A,mul(triple,[last[0]]))
        B=add(B,mul(triple,[last[1]]))

    def norm_coeffs(C):
        w,x,y,z=[sum(t*s for t,s in zip(C,C[k:])) for k in range(4)]
        return [v//32 for v in [w-2*y,2*x-6*z,4*y,8*z]]

    return [v//2 for v in A],[v//2 for v in B],norm_coeffs(A),norm_coeffs(B)


if __name__=='__main__':
    # Exploratory elimination of derivative radicals and rational factors.
    for n in [22,279,319,360]:
        A,B,a,b=reduce_row(n)
        u,v=diff(a),diff(b)
        d=sub(mul(u,u,b),mul(v,v,a))
        d=[i//gcd(*d) for i in d]
        print(n,A,B,a,b,'stationarity polynomial',d)
        for denom in range(1,21):
            for i in range(-6*denom,6*denom+1):
                if gcd(i,denom)!=1:
                    continue
                r=F(i,denom)
                while d and not val(d,r):
                    q=d[1:]
                    for j in reversed(range(len(q)-1)):
                        q[j]+=r*q[j+1]
                    d=[int(v/denom) for v in q]
                    print('remove root',r,'leaving',d)
