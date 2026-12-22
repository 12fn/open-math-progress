"""Signed adjacency matchings by chromosome count and k-break distance."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
import sys

from base.distances import moments
from evaluate import residual, divide, accumulate, ONE, Ring


def small_residual(n,q):
    """Direct finite prefix for large q, used only for n <= q^2."""
    ring = Ring(n,q,(0,)*(q-1))
    ans = {}

    @cache
    def optimum(b):
        if not b:
            return 0
        x,*rest = b
        best = optimum(tuple(rest))
        # Enumerate submultisets using run lengths.
        items = sorted(set(rest))
        counts = [rest.count(y) for y in items]
        for used in product(*(range(t+1) for t in counts)):
            if (x+sum(i*j for i,j in zip(items,used)))%q==1:
                left = tuple(i for i,t,j in zip(items,counts,used) for _ in range(t-j))
                best = max(best,1+optimum(left))
        return best

    def visit(b,cost,p):
        z = optimum(b)
        accumulate(ans,{(0,z,x,y,w):v for (_,_,x,y,w),v in p.items()},
                   factorial(n)//prod(factorial(b.count(i)) for i in set(b)))
        for i in range(b[-1] if b else 2,min(q,n-cost+1)):
            mon = (0,)*(i-2)+(1,)+(0,)*(q-i)
            visit(b+(i,),cost+i,ring.multiply(p,mon))

    visit((),0,{ONE:1})
    optimum.cache_clear()
    return ans,0


def free_factor(n,q,rho):
    """Univariate exponential for residues with additive score, scaled by S_j."""
    factors = [{0:1}]
    for j in range(1,n+1):
        a = defaultdict(int)
        for i in range(1,j+1):
            if i%q in (0,1):
                gain = int(q==1 or i%q==1)
                f = rho*(1<<(i-1))*factorial(j-1)//factorial(j-i)
                for z,v in factors[j-i].items():
                    a[z+gain] += f*v
        factors.append({k:v for k,v in a.items() if v})
    return factors


def finish_aux(n,q,res,offset):
    a = defaultdict(int)
    for (_,z,x,y,w),v in res.items():
        if offset:
            for j in range(z+1):
                a[x,y,w,j] += v*comb(z,j)*(-offset)**(z-j)
        else:
            a[x,y,w,z] += v
    for axis,rho in enumerate((1,1,-2)):
        factor = free_factor(n,q,rho)
        out = defaultdict(int)
        for (x,y,w,z),coeff in a.items():
            if not coeff:
                continue
            d = x+y+w
            for j in (range(n-d+1) if axis!=2 else (n-d,)):
                if factor[j]:
                    e = [x,y,w]
                    e[axis] += j
                    u,v,r = e
                    scale = coeff*comb(d+j,j)
                    for i,f in factor[j].items():
                        out[u,v,r,z+i] += scale*f
        a = out
    return {k:v for k,v in a.items() if v}


def marginal(n):
    a = [1]
    for i in range(n):
        b = [0]*(i+2)
        for j,v in enumerate(a):
            b[j+1] += v
            b[j] += v*2*i
        a = b
    return a[1:]


def rows(n,k,weights=None,*,force=False,check=False,center=None,stats=None):
    if n<1 or k<2:
        raise ValueError('require n >= 1, k >= 2')
    answer = [[0]*n for _ in range(n)]
    if k>=n and not force:
        answer[0][0] = 1
        if n>1:
            for row,v in zip(answer,marginal(n)):
                row[1] = v-row[0]
        return answer
    q = k-1
    if not force and q>=6 and n<=q*q:
        p,z = small_residual(n,q)
    else:
        p,z = residual(n,q,check=check,center=center,stats=stats)
    aux = finish_aux(n,q,p,z)
    if weights is None:
        weights = moments(n)
    totals = [[0]*n for _ in range(n+1)]
    for (x,y,w,s),v in aux.items():
        vec = totals[s]
        for h,c in enumerate(weights[x,y,w]):
            vec[h] += c*v
    denom = (1<<n)*factorial(n)**2*factorial(n-1)
    for s,vec in enumerate(totals):
        d = (n-s+q-1)//q
        for h,num in enumerate(vec):
            if num:
                if num<0 or d>=n:
                    raise ArithmeticError((n,k,s,h+1,num))
                answer[h][d] += divide(num,denom)
    if list(map(sum,answer))!=marginal(n):
        raise ArithmeticError('chromosome marginal')
    return answer


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('k',type=int)
    parser.add_argument('--force',action='store_true',help='disable the two shortcuts')
    parser.add_argument('--check',action='store_true',help='audit regular moments by direct sums')
    args = parser.parse_args()
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    for h,row in enumerate(rows(args.n,args.k,force=args.force,check=args.check),1):
        print(args.n,args.k,h,*row)
