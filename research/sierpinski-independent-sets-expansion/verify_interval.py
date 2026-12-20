"""Check the finite enclosure directly, with integer arithmetic only (plus Fraction)."""
import json
import sys
from fractions import Fraction as Q
from math import factorial, comb, isqrt


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


# Return integers enclosing S * log(x). Use the first 32 odd terms of
# the atanh series after binary range reduction. Every division rounds down.
S = 1 << 128


def mantissa(a,b):
    require(0 < b <= a <= 2*b,'mantissa')
    # y=(a-b)/(a+b) is in [0,1/3]. Round y down to the S-grid.
    d = (a-b)*S//(a+b)
    w = d
    total = 0
    for j in range(32):
        total += (2*w)//(2*j+1)
        w = (w*d*d)//(S*S)
    # Series at d/S is underestimated. In scaled units the error in w
    # stays below 2 by induction, so each term loses less than 5.
    # Moving the argument by <= 1/S costs at most 3 by differentiation.
    # Tail <= 3*(1/3)^65.
    return (total,total+32*5+3+(3*S+3**65-1)//3**65)


TWO = mantissa(2,1)


def logarithm(a,b=1):
    require(a>0 and b>0,'log domain')
    if a<b:
        low, high = logarithm(b,a)
        return -high,-low
    j = a.bit_length()-b.bit_length()
    if (b << j)>a:
        j-=1
    lo, hi = mantissa(a,b << j)
    return lo+j*TWO[0], hi+j*TWO[1]


def involutions(n):
    # Explicit sum over the number of two-cycles. No ratio recursion.
    term = total = 1
    for j in range(1,n//2+1):
        term, rem = divmod(term*(n-2*j+2)*(n-2*j+1),2*j)
        require(rem==0,'two-cycle multiplicity')
        total += term
    return total


def enclosure():
    n = 4096
    root = isqrt(n)
    a,b = 127,8192
    require(root**2==n and n*a*a<=b*b and 0<a<b,'parameters')
    q = a*a+b*b
    den = q**n
    cut = 30
    count = involutions(n)
    log_i = logarithm(count)
    log_odds = logarithm(q,b*b)
    # Strict lower bound for S E[h]. Sum integer numerators and
    # divide by the common probability denominator only at the end.
    lower = 0
    norm = 0
    for k in range(cut+1):
        value = involutions(n-k)
        mult = comb(n,k)
        log_g = logarithm(value*b**k,count*a**k)
        lower += mult*a**(2*k)*b**(2*(n-k))*log_g[0]
        norm += mult*value**2
    # h(k) >= -log I_n, and for either tail sum_{k>cut} 1/k! <= 2/(cut+1)!
    tail = Q(2,factorial(cut+1))
    avg_min = Q(lower,den)-tail*log_i[1]
    # Upper correction, including odds, is log sum choose(n,k)*I_(n-k)^2/I_n^2.
    ratio_max = Q(norm,count**2)+tail
    hi_corr = logarithm(ratio_max.numerator,ratio_max.denominator)[1]
    # n = 2^12, so combine both logarithms in S*n^3*F exactly.
    require(n==2**12,'log reduction')
    fixed = S*(-n**2+2*n*root+Q(n,2)-Q(5*root,12)+Q(17,48))
    f_min = (12*n*n-n)*TWO[0]+fixed
    f_max = (12*n*n-n)*TWO[1]+fixed
    lo = (n*(2*log_i[0]+n*log_odds[0]+2*avg_min)-f_max)/S
    hi = (n*(2*log_i[1]+hi_corr)-f_min)/S
    require(lo<hi,'inverted enclosure')
    return lo,hi


def check(obj):
    require(isinstance(obj,dict) and set(obj)==set('N r scale lower upper'.split()),'fields')
    require(all(type(obj[k]) is int for k in ('N','scale','lower','upper')),'integer fields')
    require(obj['N']==4096 and obj['r']=='127/8192' and obj['scale']==10**6,'model')
    a, b = enclosure()
    # Require the tight outward rounding, so a mutation to a looser
    # endpoint fails as well.
    u, v = obj['lower'], obj['upper']
    require(u < a*10**6 < u+1 and v-1 < b*10**6 < v,'bounds')
    print('PASS  at N = 4096 the residual times 10^6 is strictly between',u,'and',v)


def unique(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'duplicate key')
    return d


if __name__=='__main__':
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else 'interval.json') as f:
            check(json.load(f,object_pairs_hook=unique))
    except (ValueError,TypeError) as e:
        sys.exit('REJECT '+str(e))
